"""Compositional typed Roc program generator for linear container update pipelines.

Generates small typed language constructs and composes them randomly into linear
state-update pipelines covering:
  - Containers: `List(U64)`, `List(Str)`, `Dict(Str, List(U64))`
  - Operations: `List.append`, `List.set`, `List.replace`, `Dict.insert`
  - Wrappers: records (`State`, nested `Outer`), nominal tag unions (`Boxed`),
    and `Try(State, [Failed(U64)])`
  - Control/abstraction: sequential composition, `if` branches, `match` unpacks,
    `Try` `?` / `match` chains, inline and higher-order lambdas, local helpers,
    and cross-module helpers (`import Helper_s<seed>`).

Every generated AST node carries both Roc source emission (`to_roc`) and an exact
pure Python reference evaluator (`eval_ref`), so the emitted `expect` checks the
exact runtime result under every compilation mode.

Usage:
    python3 -I gen.py --seed S [--depth D] [--steps N] [--no-cross-module] OUT.roc
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import os
import random
import sys
from typing import Any


# ---------------------------------------------------------------------------
# Typed state schema
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FieldSpec:
    name: str
    kind: str  # "list_u64" | "list_str" | "dict_str_list" | "u64"

    @property
    def roc_type(self) -> str:
        return {
            "list_u64": "List(U64)",
            "list_str": "List(Str)",
            "dict_str_list": "Dict(Str, List(U64))",
            "u64": "U64",
        }[self.kind]


@dataclass(frozen=True)
class StateSchema:
    fields: tuple[FieldSpec, ...]

    @property
    def container_fields(self) -> list[FieldSpec]:
        return [f for f in self.fields if f.kind != "u64"]

    def roc_record_type(self) -> str:
        inner = ", ".join(f"{f.name} : {f.roc_type}" for f in self.fields)
        return "{ " + inner + " }"

    def fresh_roc(self) -> str:
        parts = []
        for f in self.fields:
            if f.kind in ("list_u64", "list_str"):
                parts.append(f"{f.name}: List.with_capacity(8)")
            elif f.kind == "dict_str_list":
                parts.append(f"{f.name}: Dict.with_capacity(8)")
            else:
                parts.append(f"{f.name}: 0")
        return "{ " + ", ".join(parts) + " }"

    def fresh_py(self) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for f in self.fields:
            if f.kind in ("list_u64", "list_str"):
                out[f.name] = []
            elif f.kind == "dict_str_list":
                out[f.name] = {}
            else:
                out[f.name] = 0
        return out


# ---------------------------------------------------------------------------
# Small typed scalar / string / boolean expression constructs
# ---------------------------------------------------------------------------

STR_POOL = ("k0", "k1", "k2", "alpha", "beta", "gamma")
KEY_POOL = ("k0", "k1", "k2", "k3")


class U64Expr:
    def to_roc(self, i_var: str) -> str:
        raise NotImplementedError

    def eval_py(self, i_val: int) -> int:
        raise NotImplementedError


@dataclass(frozen=True)
class U64Lit(U64Expr):
    val: int

    def to_roc(self, i_var: str) -> str:
        return str(self.val)

    def eval_py(self, i_val: int) -> int:
        return self.val


@dataclass(frozen=True)
class U64Var(U64Expr):
    def to_roc(self, i_var: str) -> str:
        return i_var

    def eval_py(self, i_val: int) -> int:
        return i_val


@dataclass(frozen=True)
class U64Add(U64Expr):
    a: U64Expr
    b: U64Expr

    def to_roc(self, i_var: str) -> str:
        return f"({self.a.to_roc(i_var)} + {self.b.to_roc(i_var)})"

    def eval_py(self, i_val: int) -> int:
        return self.a.eval_py(i_val) + self.b.eval_py(i_val)


@dataclass(frozen=True)
class U64Mul(U64Expr):
    a: U64Expr
    k: int

    def to_roc(self, i_var: str) -> str:
        return f"({self.a.to_roc(i_var)} * {self.k})"

    def eval_py(self, i_val: int) -> int:
        return self.a.eval_py(i_val) * self.k


@dataclass(frozen=True)
class CondMod:
    mod: int
    rem: int

    def to_roc(self, i_var: str) -> str:
        return f"({i_var} % {self.mod} == {self.rem})"

    def eval_py(self, i_val: int) -> bool:
        return (i_val % self.mod) == self.rem


class StrExpr:
    def to_roc(self, i_var: str) -> str:
        raise NotImplementedError

    def eval_py(self, i_val: int) -> str:
        raise NotImplementedError


@dataclass(frozen=True)
class StrLit(StrExpr):
    s: str

    def to_roc(self, i_var: str) -> str:
        return f'"{self.s}"'

    def eval_py(self, i_val: int) -> str:
        return self.s


@dataclass(frozen=True)
class StrIf(StrExpr):
    cond: CondMod
    t: StrExpr
    f: StrExpr

    def to_roc(self, i_var: str) -> str:
        return f"(if {self.cond.to_roc(i_var)} {{ {self.t.to_roc(i_var)} }} else {{ {self.f.to_roc(i_var)} }})"

    def eval_py(self, i_val: int) -> str:
        return self.t.eval_py(i_val) if self.cond.eval_py(i_val) else self.f.eval_py(i_val)


# ---------------------------------------------------------------------------
# Compositional linear state-update step AST
# ---------------------------------------------------------------------------

def _indent(text: str, levels: int = 1) -> str:
    pad = "\t" * levels
    return "\n".join(pad + line if line else line for line in text.split("\n"))


def _copy_state(st: dict[str, Any]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in st.items():
        if isinstance(v, list):
            out[k] = list(v)
        elif isinstance(v, dict):
            out[k] = {dk: list(dv) for dk, dv in v.items()}
        else:
            out[k] = v
    return out


class Step:
    def to_roc(self, st_var: str, i_var: str, schema: StateSchema, gen: Gen) -> str:
        raise NotImplementedError

    def eval_py(self, st: dict[str, Any], i_val: int, env: dict[str, Any]) -> dict[str, Any]:
        raise NotImplementedError


@dataclass(frozen=True)
class FieldUpdateStep(Step):
    """Updates 1 or 2 container fields of `State` linearly and bumps `count`."""
    updates: tuple[tuple[str, str, Any], ...]  # (field_name, op_kind, payload)
    count_delta: U64Expr

    def to_roc(self, st_var: str, i_var: str, schema: StateSchema, gen: Gen) -> str:
        lines: list[str] = []
        updated_vars: dict[str, str] = {}
        for fname, op, payload in self.updates:
            vname = gen.fresh("u")
            updated_vars[fname] = vname
            if op == "list_u64_append":
                val_e: U64Expr = payload
                lines.append(f"{vname} = List.append({st_var}.{fname}, {val_e.to_roc(i_var)})")
            elif op == "list_u64_set":
                idx_off, val_e = payload
                src_v = gen.fresh("xs")
                len_v = gen.fresh("ln")
                u_v = gen.fresh("ok")
                lines.append(f"{src_v} = {st_var}.{fname}")
                lines.append(f"{len_v} = List.len({src_v})")
                lines.append(
                    f"{vname} = if {len_v} > 0 {{\n"
                    f"\tmatch List.set({src_v}, ({i_var} + {idx_off}) % {len_v}, {val_e.to_roc(i_var)}) {{\n"
                    f"\t\tOk({u_v}) => {u_v}\n"
                    f"\t\tErr(_) => List.with_capacity(4)\n"
                    f"\t}}\n"
                    f"}} else {{\n"
                    f"\tList.append({src_v}, {val_e.to_roc(i_var)})\n"
                    f"}}"
                )
            elif op == "list_u64_replace":
                idx_off, val_e = payload
                src_v = gen.fresh("xs")
                len_v = gen.fresh("ln")
                r_v = gen.fresh("rep")
                lines.append(f"{src_v} = {st_var}.{fname}")
                lines.append(f"{len_v} = List.len({src_v})")
                lines.append(
                    f"{vname} = if {len_v} > 0 {{\n"
                    f"\tmatch List.replace({src_v}, ({i_var} + {idx_off}) % {len_v}, {val_e.to_roc(i_var)}) {{\n"
                    f"\t\tOk({r_v}) => List.append({r_v}.list, {r_v}.prev)\n"
                    f"\t\tErr(_) => List.with_capacity(4)\n"
                    f"\t}}\n"
                    f"}} else {{\n"
                    f"\tList.append({src_v}, {val_e.to_roc(i_var)})\n"
                    f"}}"
                )
            elif op == "list_str_append":
                str_e: StrExpr = payload
                lines.append(f"{vname} = List.append({st_var}.{fname}, {str_e.to_roc(i_var)})")
            elif op == "list_str_set":
                idx_off, str_e = payload
                src_v = gen.fresh("ss")
                len_v = gen.fresh("ln")
                u_v = gen.fresh("ok")
                lines.append(f"{src_v} = {st_var}.{fname}")
                lines.append(f"{len_v} = List.len({src_v})")
                lines.append(
                    f"{vname} = if {len_v} > 0 {{\n"
                    f"\tmatch List.set({src_v}, ({i_var} + {idx_off}) % {len_v}, {str_e.to_roc(i_var)}) {{\n"
                    f"\t\tOk({u_v}) => {u_v}\n"
                    f"\t\tErr(_) => List.with_capacity(4)\n"
                    f"\t}}\n"
                    f"}} else {{\n"
                    f"\tList.append({src_v}, {str_e.to_roc(i_var)})\n"
                    f"}}"
                )
            elif op == "dict_insert":
                key_e, val_e1, val_e2 = payload
                lv = gen.fresh("dv")
                lines.append(f"{lv} = List.append(List.append(List.with_capacity(2), {val_e1.to_roc(i_var)}), {val_e2.to_roc(i_var)})")
                lines.append(f"{vname} = Dict.insert({st_var}.{fname}, {key_e.to_roc(i_var)}, {lv})")
            else:
                raise ValueError(f"unknown op {op!r}")

        rec_parts = []
        for f in schema.fields:
            if f.name in updated_vars:
                rec_parts.append(f"{f.name}: {updated_vars[f.name]}")
            elif f.name == "count":
                rec_parts.append(f"count: {st_var}.count + {self.count_delta.to_roc(i_var)}")
            else:
                rec_parts.append(f"{f.name}: {st_var}.{f.name}")
        lines.append("{ " + ", ".join(rec_parts) + " }")
        return "{\n" + _indent("\n".join(lines)) + "\n}"

    def eval_py(self, st: dict[str, Any], i_val: int, env: dict[str, Any]) -> dict[str, Any]:
        ns = _copy_state(st)
        for fname, op, payload in self.updates:
            if op == "list_u64_append":
                ns[fname].append(payload.eval_py(i_val))
            elif op == "list_u64_set":
                idx_off, val_e = payload
                xs = ns[fname]
                if len(xs) > 0:
                    xs[(i_val + idx_off) % len(xs)] = val_e.eval_py(i_val)
                else:
                    xs.append(val_e.eval_py(i_val))
            elif op == "list_u64_replace":
                idx_off, val_e = payload
                xs = ns[fname]
                if len(xs) > 0:
                    idx = (i_val + idx_off) % len(xs)
                    prev = xs[idx]
                    xs[idx] = val_e.eval_py(i_val)
                    xs.append(prev)
                else:
                    xs.append(val_e.eval_py(i_val))
            elif op == "list_str_append":
                ns[fname].append(payload.eval_py(i_val))
            elif op == "list_str_set":
                idx_off, str_e = payload
                ss = ns[fname]
                if len(ss) > 0:
                    ss[(i_val + idx_off) % len(ss)] = str_e.eval_py(i_val)
                else:
                    ss.append(str_e.eval_py(i_val))
            elif op == "dict_insert":
                key_e, val_e1, val_e2 = payload
                ns[fname][key_e.eval_py(i_val)] = [val_e1.eval_py(i_val), val_e2.eval_py(i_val)]
        ns["count"] += self.count_delta.eval_py(i_val)
        return ns


@dataclass(frozen=True)
class SeqStep(Step):
    first: Step
    second: Step

    def to_roc(self, st_var: str, i_var: str, schema: StateSchema, gen: Gen) -> str:
        mid = gen.fresh("s")
        s1 = self.first.to_roc(st_var, i_var, schema, gen)
        s2 = self.second.to_roc(mid, i_var, schema, gen)
        return "{\n" + _indent(f"{mid} = {s1}\n{s2}") + "\n}"

    def eval_py(self, st: dict[str, Any], i_val: int, env: dict[str, Any]) -> dict[str, Any]:
        mid = self.first.eval_py(st, i_val, env)
        return self.second.eval_py(mid, i_val, env)


@dataclass(frozen=True)
class IfStep(Step):
    cond: CondMod
    then_step: Step
    else_step: Step

    def to_roc(self, st_var: str, i_var: str, schema: StateSchema, gen: Gen) -> str:
        t_src = self.then_step.to_roc(st_var, i_var, schema, gen)
        e_src = self.else_step.to_roc(st_var, i_var, schema, gen)
        return (
            f"if {self.cond.to_roc(i_var)} {{\n"
            + _indent(t_src)
            + "\n} else {\n"
            + _indent(e_src)
            + "\n}"
        )

    def eval_py(self, st: dict[str, Any], i_val: int, env: dict[str, Any]) -> dict[str, Any]:
        if self.cond.eval_py(i_val):
            return self.then_step.eval_py(st, i_val, env)
        return self.else_step.eval_py(st, i_val, env)


@dataclass(frozen=True)
class TryMatchStep(Step):
    """Wraps `inner` into `Try(State, [Failed(U64)])`, unpacks via `match`, continues linearly."""
    inner: Step
    after: Step

    def to_roc(self, st_var: str, i_var: str, schema: StateSchema, gen: Gen) -> str:
        res_v = gen.fresh("tr")
        ok_v = gen.fresh("ok")
        inner_src = self.inner.to_roc(st_var, i_var, schema, gen)
        after_src = self.after.to_roc(ok_v, i_var, schema, gen)
        body = (
            f"{res_v} : Try(State, [Failed(U64)])\n"
            f"{res_v} = Ok({inner_src})\n"
            f"match {res_v} {{\n"
            f"\tOk({ok_v}) => {after_src}\n"
            f"\tErr(_) => {schema.fresh_roc()}\n"
            f"}}"
        )
        return "{\n" + _indent(body) + "\n}"

    def eval_py(self, st: dict[str, Any], i_val: int, env: dict[str, Any]) -> dict[str, Any]:
        ok_st = self.inner.eval_py(st, i_val, env)
        return self.after.eval_py(ok_st, i_val, env)


@dataclass(frozen=True)
class NominalWrapStep(Step):
    """Wraps `State` in `Boxed.Live(...)`, unpacks via `match`, continues linearly."""
    inner: Step

    def to_roc(self, st_var: str, i_var: str, schema: StateSchema, gen: Gen) -> str:
        wv = gen.fresh("bx")
        uv = gen.fresh("un")
        inner_src = self.inner.to_roc(uv, i_var, schema, gen)
        body = (
            f"{wv} = Boxed.Live({st_var})\n"
            f"match {wv} {{\n"
            f"\tLive({uv}) => {inner_src}\n"
            f"\tGone(_) => {schema.fresh_roc()}\n"
            f"}}"
        )
        return "{\n" + _indent(body) + "\n}"

    def eval_py(self, st: dict[str, Any], i_val: int, env: dict[str, Any]) -> dict[str, Any]:
        return self.inner.eval_py(st, i_val, env)


@dataclass(frozen=True)
class NestedRecordStep(Step):
    """Wraps `State` in `Outer : { inner : State, step : U64 }` and projects it back out."""
    inner: Step

    def to_roc(self, st_var: str, i_var: str, schema: StateSchema, gen: Gen) -> str:
        ov = gen.fresh("out")
        iv = gen.fresh("inn")
        sv = gen.fresh("stp")
        inner_src = self.inner.to_roc(iv, sv, schema, gen)
        body = (
            f"{ov} : Outer\n"
            f"{ov} = {{ inner: {st_var}, step: {i_var} }}\n"
            f"{iv} = {ov}.inner\n"
            f"{sv} = {ov}.step\n"
            f"{inner_src}"
        )
        return "{\n" + _indent(body) + "\n}"

    def eval_py(self, st: dict[str, Any], i_val: int, env: dict[str, Any]) -> dict[str, Any]:
        return self.inner.eval_py(st, i_val, env)


@dataclass(frozen=True)
class LambdaStep(Step):
    """Applies a linear state transform via a higher-order combinator `apply_state` or direct lambda."""
    body: Step
    via_hof: bool

    def to_roc(self, st_var: str, i_var: str, schema: StateSchema, gen: Gen) -> str:
        pv = gen.fresh("ls")
        b_src = self.body.to_roc(pv, i_var, schema, gen)
        if self.via_hof:
            return f"apply_state({st_var}, |{pv}| {b_src})"
        return f"(|{pv}| {b_src})({st_var})"

    def eval_py(self, st: dict[str, Any], i_val: int, env: dict[str, Any]) -> dict[str, Any]:
        return self.body.eval_py(st, i_val, env)


@dataclass(frozen=True)
class CallHelperStep(Step):
    """Calls a generated local or cross-module helper (returning `State` or `Try(State, [Failed(U64)])`)."""
    callee_name: str
    returns_try: bool
    key: str

    def to_roc(self, st_var: str, i_var: str, schema: StateSchema, gen: Gen) -> str:
        if not self.returns_try:
            return f"{self.callee_name}({st_var}, {i_var})"
        ok_v = gen.fresh("ok")
        return (
            f"match {self.callee_name}({st_var}, {i_var}) {{\n"
            f"\tOk({ok_v}) => {ok_v}\n"
            f"\tErr(_) => {schema.fresh_roc()}\n"
            f"}}"
        )

    def eval_py(self, st: dict[str, Any], i_val: int, env: dict[str, Any]) -> dict[str, Any]:
        fn_step: Step = env[self.key]
        return fn_step.eval_py(st, i_val, env)


@dataclass(frozen=True)
class FnDef:
    key: str
    name: str
    returns_try: bool
    body: Step


# ---------------------------------------------------------------------------
# Compositional Generator
# ---------------------------------------------------------------------------

class Gen:
    def __init__(self, seed: int, depth: int = 3, cross_module: bool = True) -> None:
        self.seed = seed
        self.r = random.Random(seed)
        self.depth = depth
        self.cross_module = cross_module
        self.n = 0
        self.schema = self._gen_schema()
        self.mod_name = f"Helper_s{seed}"
        self.mod_fns: list[FnDef] = []
        self.local_fns: list[FnDef] = []

    def fresh(self, prefix: str = "v") -> str:
        self.n += 1
        return f"{prefix}{self.n}"

    def _gen_schema(self) -> StateSchema:
        pool = [
            FieldSpec("nums", "list_u64"),
            FieldSpec("names", "list_str"),
            FieldSpec("table", "dict_str_list"),
            FieldSpec("extra", "list_u64"),
        ]
        k = self.r.randint(2, 3)
        chosen = self.r.sample(pool, k)
        # Always include count : U64 so every step touches a scalar field alongside containers.
        chosen.append(FieldSpec("count", "u64"))
        return StateSchema(tuple(chosen))

    def gen_u64(self, d: int = 1) -> U64Expr:
        if d <= 0 or self.r.random() < 0.35:
            return U64Var() if self.r.random() < 0.55 else U64Lit(self.r.randint(1, 5))
        c = self.r.randrange(3)
        if c == 0:
            return U64Add(self.gen_u64(d - 1), self.gen_u64(d - 1))
        if c == 1:
            return U64Mul(self.gen_u64(d - 1), self.r.randint(2, 3))
        return U64Add(U64Var(), U64Lit(self.r.randint(1, 4)))

    def gen_cond(self) -> CondMod:
        mod = self.r.choice([2, 3])
        rem = self.r.randrange(mod)
        return CondMod(mod, rem)

    def gen_str(self, d: int = 1, keys_only: bool = False) -> StrExpr:
        pool = KEY_POOL if keys_only else STR_POOL
        if d <= 0 or self.r.random() < 0.5:
            return StrLit(self.r.choice(pool))
        return StrIf(self.gen_cond(), self.gen_str(d - 1, keys_only), self.gen_str(d - 1, keys_only))

    def gen_field_update(self) -> FieldUpdateStep:
        cfields = self.schema.container_fields
        k = self.r.randint(1, min(2, len(cfields)))
        picked = self.r.sample(cfields, k)
        updates: list[tuple[str, str, Any]] = []
        for f in picked:
            if f.kind == "list_u64":
                op = self.r.choice(["list_u64_append", "list_u64_set", "list_u64_replace"])
                if op == "list_u64_append":
                    updates.append((f.name, op, self.gen_u64(1)))
                else:
                    updates.append((f.name, op, (self.r.randint(0, 3), self.gen_u64(1))))
            elif f.kind == "list_str":
                op = self.r.choice(["list_str_append", "list_str_set"])
                if op == "list_str_append":
                    updates.append((f.name, op, self.gen_str(1)))
                else:
                    updates.append((f.name, op, (self.r.randint(0, 2), self.gen_str(1))))
            elif f.kind == "dict_str_list":
                updates.append((f.name, "dict_insert", (self.gen_str(1, keys_only=True), self.gen_u64(1), self.gen_u64(0))))
        return FieldUpdateStep(tuple(updates), U64Add(U64Var(), U64Lit(1)))

    def gen_step(
        self,
        d: int,
        *,
        allow_nominal: bool,
        allow_nested: bool,
        allow_hof: bool,
        available_calls: list[FnDef],
    ) -> Step:
        if d <= 0:
            return self.gen_field_update()

        choices: list[str] = ["field", "seq", "if", "try", "lambda_direct"]
        if allow_nominal:
            choices.append("nominal")
        if allow_nested:
            choices.append("nested")
        if allow_hof:
            choices.append("lambda_hof")
        if available_calls:
            choices.extend(["call", "call"])

        pick = self.r.choice(choices)
        if pick == "field":
            return self.gen_field_update()
        if pick == "seq":
            return SeqStep(
                self.gen_step(d - 1, allow_nominal=allow_nominal, allow_nested=allow_nested, allow_hof=allow_hof, available_calls=available_calls),
                self.gen_step(d - 1, allow_nominal=allow_nominal, allow_nested=allow_nested, allow_hof=allow_hof, available_calls=available_calls),
            )
        if pick == "if":
            return IfStep(
                self.gen_cond(),
                self.gen_step(d - 1, allow_nominal=allow_nominal, allow_nested=allow_nested, allow_hof=allow_hof, available_calls=available_calls),
                self.gen_step(d - 1, allow_nominal=allow_nominal, allow_nested=allow_nested, allow_hof=allow_hof, available_calls=available_calls),
            )
        if pick == "try":
            return TryMatchStep(
                self.gen_step(d - 1, allow_nominal=allow_nominal, allow_nested=allow_nested, allow_hof=allow_hof, available_calls=available_calls),
                self.gen_step(max(d - 2, 0), allow_nominal=allow_nominal, allow_nested=allow_nested, allow_hof=allow_hof, available_calls=available_calls),
            )
        if pick == "nominal":
            return NominalWrapStep(
                self.gen_step(d - 1, allow_nominal=allow_nominal, allow_nested=allow_nested, allow_hof=allow_hof, available_calls=available_calls)
            )
        if pick == "nested":
            return NestedRecordStep(
                self.gen_step(d - 1, allow_nominal=allow_nominal, allow_nested=allow_nested, allow_hof=allow_hof, available_calls=available_calls)
            )
        if pick == "lambda_direct":
            return LambdaStep(
                self.gen_step(d - 1, allow_nominal=allow_nominal, allow_nested=allow_nested, allow_hof=allow_hof, available_calls=available_calls),
                via_hof=False,
            )
        if pick == "lambda_hof":
            return LambdaStep(
                self.gen_step(d - 1, allow_nominal=allow_nominal, allow_nested=allow_nested, allow_hof=allow_hof, available_calls=available_calls),
                via_hof=True,
            )
        if pick == "call":
            fn = self.r.choice(available_calls)
            return CallHelperStep(callee_name=fn.name, returns_try=fn.returns_try, key=fn.key)
        return self.gen_field_update()

    def build_program(self, n_iters: int = 5) -> tuple[str | None, str, int]:
        """Return `(helper_module_src_or_None, main_src, expected_u64)`."""
        env: dict[str, Step] = {}

        # 1. Cross-module helper functions (in sibling module `Helper_s<seed>.roc`)
        helper_src: str | None = None
        if self.cross_module:
            n_mod = self.r.randint(1, 2)
            mod_lines = [
                f"{self.mod_name} := [].{{",
                f"\tState : {self.schema.roc_record_type()}",
                "",
            ]
            for idx in range(n_mod):
                fname = f"m{idx}"
                returns_try = self.r.random() < 0.65
                step = self.gen_step(
                    max(self.depth - 1, 1),
                    allow_nominal=False,
                    allow_nested=False,
                    allow_hof=False,
                    available_calls=list(self.mod_fns),
                )
                fdef = FnDef(
                    key=f"mod:{fname}",
                    name=f"{self.mod_name}.{fname}",
                    returns_try=returns_try,
                    body=step,
                )
                self.mod_fns.append(fdef)
                env[fdef.key] = step

                ret_ty = "Try(State, [Failed(U64)])" if returns_try else "State"
                body_roc = step.to_roc("st", "i", self.schema, self)
                if returns_try:
                    body_roc = f"Ok({body_roc})"
                mod_lines.append(f"\t{fname} : State, U64 -> {ret_ty}")
                mod_lines.append(f"\t{fname} = |st, i| {body_roc}")
                mod_lines.append("")
            mod_lines.append("}")
            helper_src = "\n".join(mod_lines) + "\n"

        # 2. Local helper functions in Main
        n_local = self.r.randint(2, 3)
        main_lines: list[str] = []
        if self.cross_module:
            main_lines.append(f"import {self.mod_name}")
            main_lines.append("")
            main_lines.append(f"State : {self.mod_name}.State")
        else:
            main_lines.append(f"State : {self.schema.roc_record_type()}")
        main_lines.extend([
            "Boxed := [Live(State), Gone(U64)]",
            "Outer : { inner : State, step : U64 }",
            "",
            "apply_state : State, (State -> State) -> State",
            "apply_state = |st, f| f(st)",
            "",
        ])

        avail: list[FnDef] = list(self.mod_fns)
        for idx in range(n_local):
            fname = f"h{idx}"
            returns_try = self.r.random() < 0.55
            step = self.gen_step(
                max(self.depth - 1, 1),
                allow_nominal=True,
                allow_nested=True,
                allow_hof=True,
                available_calls=list(avail),
            )
            fdef = FnDef(key=f"loc:{fname}", name=fname, returns_try=returns_try, body=step)
            self.local_fns.append(fdef)
            avail.append(fdef)
            env[fdef.key] = step

            ret_ty = "Try(State, [Failed(U64)])" if returns_try else "State"
            body_roc = step.to_roc("st", "i", self.schema, self)
            if returns_try:
                body_roc = f"Ok({body_roc})"
            main_lines.append(f"{fname} : State, U64 -> {ret_ty}")
            main_lines.append(f"{fname} = |st, i| {body_roc}")
            main_lines.append("")

        # 3. Top-level pipeline composed from available local & cross-module helpers + constructs
        pipeline_step = self.gen_step(
            self.depth,
            allow_nominal=True,
            allow_nested=True,
            allow_hof=True,
            available_calls=list(avail),
        )
        # Ensure at least one cross-module call is exercised when cross_module is enabled.
        if self.cross_module and self.mod_fns:
            mf = self.r.choice(self.mod_fns)
            pipeline_step = SeqStep(
                pipeline_step,
                CallHelperStep(callee_name=mf.name, returns_try=mf.returns_try, key=mf.key),
            )

        pipe_roc = pipeline_step.to_roc("st", "i", self.schema, self)
        main_lines.append("pipeline : State, U64 -> State")
        main_lines.append(f"pipeline = |st, i| {pipe_roc}")
        main_lines.append("")

        # 4. Pure reference evaluation in Python
        py_st = self.schema.fresh_py()
        for i_val in range(n_iters):
            py_st = pipeline_step.eval_py(py_st, i_val, env)
        expected = self._summarize_py(py_st)

        # 5. Summary + driver loop + expect
        main_lines.append("summarize : State -> U64")
        main_lines.append("summarize = |st| {")
        sum_terms = ["st.count"]
        for f in self.schema.container_fields:
            if f.kind == "list_u64":
                ln_v = f"len_{f.name}"
                hd_v = f"hd_{f.name}"
                tl_v = f"tl_{f.name}"
                main_lines.append(f"\t{ln_v} = List.len(st.{f.name})")
                main_lines.append(f"\t{hd_v} = match List.get(st.{f.name}, 0) {{ Ok(v) => v, Err(_) => 0 }}")
                main_lines.append(
                    f"\t{tl_v} = if {ln_v} > 0 {{ match List.get(st.{f.name}, {ln_v} - 1) {{ Ok(v) => v, Err(_) => 0 }} }} else {{ 0 }}"
                )
                sum_terms.extend([ln_v, hd_v, tl_v])
            elif f.kind == "list_str":
                ln_v = f"len_{f.name}"
                hd_v = f"hd_{f.name}"
                main_lines.append(f"\t{ln_v} = List.len(st.{f.name})")
                main_lines.append(
                    f"\t{hd_v} = match List.get(st.{f.name}, 0) {{ Ok(s) => Str.count_utf8_bytes(s), Err(_) => 0 }}"
                )
                sum_terms.extend([ln_v, hd_v])
            elif f.kind == "dict_str_list":
                ln_v = f"len_{f.name}"
                k0_v = f"k0_{f.name}"
                k1_v = f"k1_{f.name}"
                main_lines.append(f"\t{ln_v} = Dict.len(st.{f.name})")
                main_lines.append(f"\t{k0_v} = match Dict.get(st.{f.name}, \"k0\") {{ Ok(vs) => List.len(vs), Err(_) => 0 }}")
                main_lines.append(f"\t{k1_v} = match Dict.get(st.{f.name}, \"k1\") {{ Ok(vs) => List.len(vs), Err(_) => 0 }}")
                sum_terms.extend([ln_v, k0_v, k1_v])
        main_lines.append("\t" + " + ".join(sum_terms))
        main_lines.append("}")
        main_lines.append("")

        main_lines.extend([
            "run : U64 -> U64",
            "run = |n| {",
            f"\tvar $st = {self.schema.fresh_roc()}",
            "\tvar $i = 0",
            "\twhile $i < n {",
            "\t\t$st = pipeline($st, $i)",
            "\t\t$i = $i + 1",
            "\t}",
            "\tsummarize($st)",
            "}",
            "",
            f"expect run({n_iters}) == {expected}",
            "",
        ])

        return helper_src, "\n".join(main_lines), expected

    def _summarize_py(self, st: dict[str, Any]) -> int:
        total = st["count"]
        for f in self.schema.container_fields:
            val = st[f.name]
            if f.kind == "list_u64":
                total += len(val)
                if len(val) > 0:
                    total += val[0] + val[-1]
            elif f.kind == "list_str":
                total += len(val)
                if len(val) > 0:
                    total += len(val[0].encode("utf-8"))
            elif f.kind == "dict_str_list":
                total += len(val)
                if "k0" in val:
                    total += len(val["k0"])
                if "k1" in val:
                    total += len(val["k1"])
        return total


def generate_to_path(
    out_roc: str,
    *,
    seed: int = 1,
    depth: int = 3,
    n_iters: int = 5,
    cross_module: bool = True,
) -> tuple[str | None, str, int]:
    gen = Gen(seed=seed, depth=depth, cross_module=cross_module)
    helper_src, main_src, expected = gen.build_program(n_iters=n_iters)
    out_abs = os.path.abspath(out_roc)
    out_dir = os.path.dirname(out_abs)
    os.makedirs(out_dir, exist_ok=True)
    helper_path: str | None = None
    if helper_src is not None:
        helper_path = os.path.join(out_dir, f"{gen.mod_name}.roc")
        with open(helper_path, "w", encoding="utf-8") as f:
            f.write(helper_src)
    with open(out_abs, "w", encoding="utf-8") as f:
        f.write(main_src)
    return helper_path, out_abs, expected


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Generate a compositional linear-pipeline Roc program with reference oracle.")
    ap.add_argument("out", help="Output main .roc file path")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--depth", type=int, default=3)
    ap.add_argument("--iters", type=int, default=5)
    ap.add_argument("--no-cross-module", action="store_true")
    args = ap.parse_args(argv)
    helper_path, main_path, expected = generate_to_path(
        args.out,
        seed=args.seed,
        depth=args.depth,
        n_iters=args.iters,
        cross_module=not args.no_cross_module,
    )
    extra = f" (helper={helper_path})" if helper_path else ""
    print(f"generated {main_path}{extra} seed={args.seed} expected={expected}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
