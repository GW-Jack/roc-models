"""Compositional typed random DAG generator and Roc app emitter for str-iter-contract.

Generates well-typed Roc programs without any handwritten scenario catalogs:
- `str` suite: compositional `Str` operation DAGs with top-level static immortal
  constants, runtime-allocated heap/small/pre-reserved strings targeting exact
  UTF-8 byte boundaries (0, 1, 22, 23, 24, 25, 47, 48), multi-byte UTF-8
  (`é`, `中`, `🚀`), ASCII & Unicode whitespace, invalid/valid UTF-8 byte lists,
  seamless slices (`trim`, `drop_prefix`, `drop_suffix`, `split_on`,
  `split_first`, `split_last`, `drop_first_bytes`, `drop_last_bytes`), unique
  in-place mutation chains, string interpolation, and string pattern matching,
  while keeping multiple earlier snapshots and static constants live until after
  all mutations.
- `iter` suite: compositional branching `Iter` DAGs over `List.iter`,
  `List.iter_rev`, `Str.iter_utf8` (including seamless-sliced strings),
  `Dict.iter`, `Dict.iter_rev`, `Set.iter`, `Set.iter_rev`, `Iter.single`,
  `Iter.custom`, and `Range.iter` / `Range.iter_rev`, chaining 2-5 lazy
  adapters (`map`, `keep_if`, `drop_if`, `keep_oks`, `keep_errs`, `take_first`,
  `drop_first`, `step_by`, `with_index`, `prepended`, `append`, `concat`,
  `iter`) with closures capturing runtime heap `Str` and `List` values, and
  terminating in multiple consumers (`List.from_iter`, `Iter.collect`,
  `Dict.from_iter`, `Set.from_iter`, `Iter.fold`, `Iter.first`, `Iter.next`,
  `Iter.sum`, `Iter.product`, `Iter.min`, `Iter.max`, `Iter.len_if_known`, and
  short-circuiting `for` loops).
"""
from __future__ import annotations

import random
from typing import Any

import ref_eval as ref
from ref_eval import (
    IterCase,
    IterConsumer,
    IterSource,
    IterStep,
    IterVal,
    Prog,
    StaticStr,
    StrCase,
    StrPatArm,
    StrStep,
)


# --------------------------------------------------------------------------------------------- Roc literal emitters

def _roc_str_body(s: str) -> str:
    """Emit the inside of a Roc string/pattern literal with safe escapes."""
    out: list[str] = []
    for ch in s:
        c = ord(ch)
        if ch in '"\\$' or c < 0x20 or c >= 0x7F:
            out.append(f"\\u({c:x})")
        else:
            out.append(ch)
    return "".join(out)


def roc_string(s: str) -> str:
    return '"' + _roc_str_body(s) + '"'


def roc_u64(v: int) -> str:
    return f"{v}.U64"


def roc_u8(v: int) -> str:
    return f"{v}.U8"


def roc_type_name(ty: str) -> str:
    if ty == "U64":
        return "U64"
    if ty == "U8":
        return "U8"
    if ty == "Str":
        return "Str"
    if ty == "PairU64Str":
        return "(U64, Str)"
    if ty == "PairStrU64":
        return "(Str, U64)"
    if ty == "PairU64U64":
        return "(U64, U64)"
    if ty == "ListU64":
        return "List(U64)"
    raise ValueError(f"unknown type: {ty}")


def roc_runtime_str(s: str) -> str:
    """Emit a runtime-constructed Str depending on `z : U64` (runtime 0) so it is NOT immortal."""
    if not s:
        return "Str.with_capacity(z)"
    if len(s) == 1:
        return f'Str.concat({roc_string(s)}, if z == 0 "" else "!")'
    mid = len(s) // 2
    return f'Str.concat({roc_string(s[:mid])}, if z == 0 {roc_string(s[mid:])} else "!")'


def roc_runtime_bytes(bs: list[int]) -> str:
    if not bs:
        return "List.with_capacity(z)"
    return "[" + ", ".join(f"({b}.U8 + (if z == 0 0.U8 else 1.U8))" for b in bs) + "]"


def roc_runtime_val(ty: str, v: Any) -> str:
    if ty == "U64":
        return f"({v}.U64 + z)"
    if ty == "U8":
        return f"({v}.U8 + (if z == 0 0.U8 else 1.U8))"
    if ty == "Str":
        return roc_runtime_str(v)
    if ty == "PairU64Str":
        return f"(({v[0]}.U64 + z), {roc_runtime_str(v[1])})"
    if ty == "PairStrU64":
        return f"({roc_runtime_str(v[0])}, ({v[1]}.U64 + z))"
    if ty == "PairU64U64":
        return f"(({v[0]}.U64 + z), ({v[1]}.U64 + z))"
    if ty == "ListU64":
        if not v:
            return "List.with_capacity(z)"
        return "[" + ", ".join(f"({x}.U64 + z)" for x in v) + "]"
    raise ValueError(f"unknown type: {ty}")


# --------------------------------------------------------------------------------------------- Compositional Str value generators

TARGET_BYTE_LENS = [0, 1, 2, 7, 15, 22, 23, 24, 25, 31, 47, 48]

ASCII_ATOMS = ["a", "B", "z", "0", "9", ":", ",", "-", "_", "/", "x", "Q"]
UTF8_ATOMS = ["é", "中", "🚀", "Ω", "ß"]  # 2B, 3B, 4B, 2B, 2B
WS_ATOMS = [" ", "\t", "\n", "\r", "\u00A0", "\u3000"]
DELIM_POOL = ["", ":", "::", ",", "-", "ab", "é", "中", " ", "\n", "🚀"]


def _build_exact_byte_str(rng: random.Random, target_bytes: int, allow_ws: bool = True, allow_utf8: bool = True) -> str:
    """Compositionally assemble a valid UTF-8 string of exact UTF-8 byte length `target_bytes`."""
    if target_bytes == 0:
        return ""
    pieces: list[str] = []
    rem = target_bytes

    # Optionally wrap with leading/trailing whitespace.
    lead_ws = ""
    trail_ws = ""
    if allow_ws and rem >= 3 and rng.random() < 0.35:
        cand_ws = [w for w in WS_ATOMS if len(w.encode("utf-8")) <= rem - 1]
        if cand_ws:
            lead_ws = rng.choice(cand_ws)
            rem -= len(lead_ws.encode("utf-8"))
    if allow_ws and rem >= 2 and rng.random() < 0.35:
        cand_ws = [w for w in WS_ATOMS if len(w.encode("utf-8")) <= rem - 1]
        if cand_ws:
            trail_ws = rng.choice(cand_ws)
            rem -= len(trail_ws.encode("utf-8"))

    # Optionally include a delimiter token inside so splits/replaces/patterns hit often.
    if rem >= 4 and rng.random() < 0.45:
        d = rng.choice([x for x in DELIM_POOL if x and len(x.encode("utf-8")) <= rem - 1])
        dlen = len(d.encode("utf-8"))
        left_rem = rng.randint(0, rem - dlen)
        right_rem = rem - dlen - left_rem
        pieces.append(_fill_bytes(rng, left_rem, allow_utf8))
        pieces.append(d)
        pieces.append(_fill_bytes(rng, right_rem, allow_utf8))
    else:
        pieces.append(_fill_bytes(rng, rem, allow_utf8))

    out = lead_ws + "".join(pieces) + trail_ws
    assert len(out.encode("utf-8")) == target_bytes
    return out


def _fill_bytes(rng: random.Random, n: int, allow_utf8: bool) -> str:
    out: list[str] = []
    rem = n
    while rem > 0:
        if allow_utf8 and rem >= 2 and rng.random() < 0.35:
            cands = [ch for ch in UTF8_ATOMS if len(ch.encode("utf-8")) <= rem]
            if cands:
                ch = rng.choice(cands)
                out.append(ch)
                rem -= len(ch.encode("utf-8"))
                continue
        ch = rng.choice(ASCII_ATOMS)
        out.append(ch)
        rem -= 1
    return "".join(out)


def _rand_boundary_str(rng: random.Random) -> str:
    tlen = rng.choices(
        TARGET_BYTE_LENS,
        weights=[8, 6, 4, 5, 5, 10, 14, 14, 10, 6, 9, 9],
    )[0]
    return _build_exact_byte_str(rng, tlen, allow_ws=True, allow_utf8=True)


def _rand_utf8_bytes(rng: random.Random) -> list[int]:
    """Compositionally assemble valid or adversarial UTF-8 byte sequences."""
    kind = rng.choices(
        ["valid_boundary", "invalid_start", "truncated", "expected_cont", "overlong", "surrogate", "too_large", "mixed_lossy"],
        weights=[26, 12, 12, 10, 10, 10, 10, 10],
    )[0]
    prefix_len = rng.choice([0, 1, 5, 22, 23, 24])
    prefix = list(_build_exact_byte_str(rng, prefix_len, allow_ws=False, allow_utf8=True).encode("utf-8"))
    suffix = list(_build_exact_byte_str(rng, rng.choice([0, 1, 4, 10]), allow_ws=False, allow_utf8=True).encode("utf-8"))

    if kind == "valid_boundary":
        tlen = rng.choice([0, 1, 22, 23, 24, 25, 48])
        return list(_build_exact_byte_str(rng, tlen, allow_ws=True, allow_utf8=True).encode("utf-8"))
    if kind == "invalid_start":
        bad = rng.choice([[0xFF], [0x80], [0xBF], [0xF8], [0x80, 0xBF, 0xFE, 0xFF]])
        return prefix + bad + suffix
    if kind == "truncated":
        bad = rng.choice([[0xC3], [0xE4], [0xE4, 0xB8], [0xF0, 0x9F], [0xF0, 0x9F, 0x9A]])
        return prefix + bad
    if kind == "expected_cont":
        bad = rng.choice([[0xC3, 0x41], [0xE4, 0x41, 0xAD], [0xE4, 0xB8, 0x20], [0xF0, 0x9F, 0x41, 0x80]])
        return prefix + bad + suffix
    if kind == "overlong":
        bad = rng.choice([[0xC0, 0xAF], [0xC1, 0x80], [0xE0, 0x80, 0xAF], [0xF0, 0x80, 0x80, 0xAF]])
        return prefix + bad + suffix
    if kind == "surrogate":
        bad = rng.choice([[0xED, 0xA0, 0x80], [0xED, 0xBF, 0xBF], [0xED, 0xB0, 0x80]])
        return prefix + bad + suffix
    if kind == "too_large":
        bad = rng.choice([[0xF4, 0x90, 0x80, 0x80], [0xF5, 0x80, 0x80, 0x80], [0xF7, 0xBF, 0xBF, 0xBF]])
        return prefix + bad + suffix
    # mixed_lossy: multiple invalid spans separated by valid ASCII and multi-byte UTF-8
    seg1 = list("Roc".encode("utf-8"))
    seg2 = list("café".encode("utf-8"))
    seg3 = list("🚀".encode("utf-8"))
    b1 = rng.choice([[0xFF, 0x80], [0xC3], [0xED, 0xA0, 0x80]])
    b2 = rng.choice([[0xFE], [0xE4, 0xB8], [0xF4, 0x90, 0x80, 0x80]])
    return prefix[:6] + b1 + seg1 + b2 + seg2 + [0x81, 0x82] + seg3


def _pick_relevant_delim(rng: random.Random, s: str) -> str:
    """Pick a delimiter that often (but not always) appears in `s` or is empty."""
    r = rng.random()
    if r < 0.15:
        return ""
    if r < 0.65 and s:
        # Pick a 1- or 2-char slice directly from `s` so matches happen frequently!
        i = rng.randrange(len(s))
        ln = rng.choice([1, 1, 2])
        sub = s[i : i + ln]
        if sub:
            return sub
    return rng.choice(DELIM_POOL)


def _pick_relevant_affix(rng: random.Random, s: str, is_prefix: bool) -> str:
    r = rng.random()
    if r < 0.12:
        return ""
    if r < 0.65 and s:
        k = rng.randint(1, min(len(s), 6))
        return s[:k] if is_prefix else s[-k:]
    return _build_exact_byte_str(rng, rng.choice([1, 2, 4, 8]), allow_ws=False, allow_utf8=True)


def _gen_str_pattern_arms(rng: random.Random, sample_s: str) -> list[StrPatArm]:
    """Compositionally build 3-5 string pattern arms targeting `sample_s` and variants."""
    arms: list[StrPatArm] = []
    n_arms = rng.randint(3, 5)
    used_exact: set[str] = set()

    for ai in range(n_arms):
        tag = f"m{ai}"
        shape = rng.choices(
            ["exact", "prefix_tail", "head_suffix", "prefix_mid_suffix", "two_delim_tail", "two_delim_exact", "discard_mid"],
            weights=[18, 18, 16, 16, 12, 10, 10],
        )[0]

        if shape == "exact":
            lit = sample_s if (rng.random() < 0.35 and sample_s not in used_exact) else _build_exact_byte_str(
                rng, rng.choice([0, 1, 4, 23, 24]), allow_ws=False, allow_utf8=True
            )
            if lit in used_exact:
                lit = lit + str(ai)
            used_exact.add(lit)
            arms.append(StrPatArm("exact", lit, [], [], "exact", tag))
        elif shape == "prefix_tail":
            pre = _pick_relevant_affix(rng, sample_s, True) or "p"
            arms.append(StrPatArm("interp", pre, [""], [True], "tail", tag))
        elif shape == "head_suffix":
            suf = _pick_relevant_affix(rng, sample_s, False) or "s"
            arms.append(StrPatArm("interp", "", [suf], [True], "exact", tag))
        elif shape == "prefix_mid_suffix":
            pre = _pick_relevant_affix(rng, sample_s, True) or "a"
            suf = _pick_relevant_affix(rng, sample_s, False) or "b"
            arms.append(StrPatArm("interp", pre, [suf], [True], "exact", tag))
        elif shape == "two_delim_tail":
            d1 = _pick_relevant_delim(rng, sample_s) or ":"
            arms.append(StrPatArm("interp", "", [d1, ""], [True, True], "tail", tag))
        elif shape == "two_delim_exact":
            d1 = _pick_relevant_delim(rng, sample_s) or ":"
            d2 = _pick_relevant_affix(rng, sample_s, False) or "-"
            arms.append(StrPatArm("interp", "", [d1, d2], [True, True], "exact", tag))
        else:  # discard_mid
            pre = _pick_relevant_affix(rng, sample_s, True)
            d1 = _pick_relevant_delim(rng, sample_s) or ":"
            arms.append(StrPatArm("interp", pre, [d1, ""], [False, True], "tail", tag))

    return arms


def _gen_str_case(rng: random.Random, static_strs: list[StaticStr]) -> StrCase:
    statics_map = {ss.name: ss.value for ss in static_strs}
    env: dict[str, str] = dict(statics_map)
    steps: list[StrStep] = []
    live_vars: list[str] = []
    static_refs: list[str] = []

    def add_step(op: str, args: tuple[Any, ...]) -> str:
        v = f"s{len(steps)}"
        st = StrStep(v, op, args)
        val, _ = ref.eval_str_step(env, statics_map, st)
        env[v] = val
        steps.append(st)
        live_vars.append(v)
        return v

    # 1. Roots: 2-3 roots mixing static constants, runtime boundary strings, with_capacity, from_utf8(_lossy).
    n_roots = rng.randint(2, 3)
    for r_i in range(n_roots):
        rkind = rng.choices(
            ["static", "runtime", "with_capacity", "from_utf8_lossy", "from_utf8"],
            weights=[28, 28, 16, 14, 14],
        )[0]
        if rkind == "static" and static_strs:
            ss = rng.choice(static_strs)
            if ss.name not in static_refs:
                static_refs.append(ss.name)
            add_step("static", (ss.name,))
        elif rkind == "with_capacity":
            cap = rng.choice([0, 8, 23, 24, 32, 64])
            init_s = _rand_boundary_str(rng)
            add_step("with_capacity", (cap, init_s))
        elif rkind == "from_utf8_lossy":
            add_step("from_utf8_lossy", (_rand_utf8_bytes(rng),))
        elif rkind == "from_utf8":
            fb = _build_exact_byte_str(rng, rng.choice([0, 5, 24]), allow_ws=False, allow_utf8=True)
            add_step("from_utf8", (_rand_utf8_bytes(rng), fb))
        else:
            add_step("runtime", (_rand_boundary_str(rng),))

    # 2. Compositional DAG steps (6-10 steps) with branching/aliasing.
    n_steps = rng.randint(6, 10)
    ops_pool = [
        ("concat", 10),
        ("concat_lit", 8),
        ("with_prefix", 7),
        ("repeat", 6),
        ("trim", 7),
        ("trim_start", 5),
        ("trim_end", 5),
        ("drop_prefix", 6),
        ("drop_suffix", 6),
        ("drop_prefix_caseless", 5),
        ("drop_first_bytes", 5),
        ("drop_last_bytes", 5),
        ("split_join", 7),
        ("split_first", 6),
        ("split_last", 6),
        ("replace_each", 6),
        ("replace_first", 5),
        ("replace_last", 5),
        ("ascii_lower", 5),
        ("ascii_upper", 5),
        ("reserve", 5),
        ("release_excess_capacity", 5),
        ("utf8_roundtrip", 5),
        ("interpolate", 9),
        ("pattern_match", 9),
        ("unique_chain", 7),
    ]
    op_names = [o for o, _ in ops_pool]
    op_weights = [w for _, w in ops_pool]

    for _ in range(n_steps):
        op = rng.choices(op_names, weights=op_weights)[0]
        src = rng.choice(live_vars)
        src_val = env[src]
        src_blen = len(src_val.encode("utf-8"))

        if op == "concat":
            other = rng.choice(live_vars)
            # Keep total string length bounded so programs stay fast & readable.
            if src_blen + len(env[other].encode("utf-8")) > 180:
                op = "trim"
            else:
                add_step("concat", (src, other))
                continue
        if op == "concat_lit":
            # Target crossing 23/24 boundary when src is small!
            if 0 < src_blen <= 23 and rng.random() < 0.6:
                need = rng.choice([23 - src_blen, 24 - src_blen, 25 - src_blen])
                lit = _build_exact_byte_str(rng, max(0, need), allow_ws=True, allow_utf8=True)
            else:
                lit = _build_exact_byte_str(rng, rng.choice([0, 1, 4, 12, 24]), allow_ws=True, allow_utf8=True)
            if src_blen + len(lit.encode("utf-8")) > 180:
                lit = lit[:8]
            add_step("concat_lit", (src, lit))
        elif op == "with_prefix":
            pre = _build_exact_byte_str(rng, rng.choice([0, 1, 3, 12, 24]), allow_ws=True, allow_utf8=True)
            if src_blen + len(pre.encode("utf-8")) > 180:
                pre = pre[:4]
            add_step("with_prefix", (src, pre))
        elif op == "repeat":
            max_cnt = 4 if src_blen <= 30 else (2 if src_blen <= 70 else 1)
            cnt = rng.choice([0, 1, min(2, max_cnt), min(3, max_cnt), max_cnt])
            add_step("repeat", (src, cnt))
        elif op in ("trim", "trim_start", "trim_end", "ascii_lower", "ascii_upper", "release_excess_capacity", "utf8_roundtrip"):
            add_step(op, (src,))
        elif op == "reserve":
            add_step("reserve", (src, rng.choice([0, 1, 16, 24, 48])))
        elif op == "drop_prefix":
            add_step("drop_prefix", (src, _pick_relevant_affix(rng, src_val, True)))
        elif op == "drop_suffix":
            add_step("drop_suffix", (src, _pick_relevant_affix(rng, src_val, False)))
        elif op == "drop_prefix_caseless":
            pre = _pick_relevant_affix(rng, src_val, True)
            if rng.random() < 0.6:
                pre = ref.roc_ascii_upper(pre) if rng.random() < 0.5 else ref.roc_ascii_lower(pre)
            fb = _build_exact_byte_str(rng, rng.choice([0, 6, 24]), allow_ws=False, allow_utf8=True)
            add_step("drop_prefix_caseless", (src, pre, fb))
        elif op in ("drop_first_bytes", "drop_last_bytes"):
            # Intentionally hit 0, mid-codepoint (BadUtf8!), valid boundary, and >= len!
            if src_blen > 0:
                cnt = rng.choice([0, 1, min(2, src_blen), src_blen // 2, max(0, src_blen - 1), src_blen, src_blen + 5])
            else:
                cnt = rng.choice([0, 1, 5])
            fb = _build_exact_byte_str(rng, rng.choice([0, 5, 24]), allow_ws=False, allow_utf8=True)
            add_step(op, (src, cnt, fb))
        elif op == "split_join":
            delim = _pick_relevant_delim(rng, src_val)
            jsep = rng.choice(["", "|", "::", "é", " — "])
            # Guard total size
            parts = ref.roc_split_on(src_val, delim)
            if len(jsep.join(parts).encode("utf-8")) > 180:
                jsep = "-"
            add_step("split_join", (src, delim, jsep))
        elif op in ("split_first", "split_last"):
            delim = _pick_relevant_delim(rng, src_val)
            pick_after = rng.choice([True, False])
            fb = _build_exact_byte_str(rng, rng.choice([0, 7, 24]), allow_ws=False, allow_utf8=True)
            add_step(op, (src, delim, pick_after, fb))
        elif op in ("replace_each", "replace_first", "replace_last"):
            delim = _pick_relevant_delim(rng, src_val)
            repl = rng.choice(["", "X", "::", "é!", "🚀", "0123456789abcdef"])
            cand_out = (
                ref.roc_replace_each(src_val, delim, repl)
                if op == "replace_each"
                else (ref.roc_replace_first(src_val, delim, repl) if op == "replace_first" else ref.roc_replace_last(src_val, delim, repl))
            )
            if len(cand_out.encode("utf-8")) > 180:
                repl = "X"
            add_step(op, (src, delim, repl))
        elif op == "interpolate":
            k = rng.randint(1, 3)
            # Filter to reasonably short vars so interpolation stays compact
            short_vars = [v for v in live_vars if len(env[v].encode("utf-8")) <= 50] or [src]
            chosen_vars = [rng.choice(short_vars) for _ in range(k)]
            # Encourage aliasing inside interpolation (same var twice)!
            if k >= 2 and rng.random() < 0.4:
                chosen_vars[1] = chosen_vars[0]
            segs = [
                _build_exact_byte_str(rng, rng.choice([0, 1, 2, 4, 8]), allow_ws=True, allow_utf8=True)
                for _ in range(k + 1)
            ]
            add_step("interpolate", (segs, chosen_vars))
        elif op == "pattern_match":
            arms = _gen_str_pattern_arms(rng, src_val)
            default_val = _build_exact_byte_str(rng, rng.choice([0, 4, 24]), allow_ws=False, allow_utf8=True)
            add_step("pattern_match", (src, arms, default_val))
        elif op == "unique_chain":
            chain: list[tuple[str, tuple[Any, ...]]] = [("reserve", (rng.choice([0, 16, 24, 40]),))]
            c_len = rng.randint(2, 4)
            cur_s = src_val
            for _ci in range(c_len):
                cop = rng.choice(["concat_lit", "trim", "trim_start", "trim_end", "ascii_lower", "ascii_upper", "drop_prefix", "drop_suffix", "release_excess_capacity"])
                if cop == "concat_lit":
                    lit = _build_exact_byte_str(rng, rng.choice([0, 2, 8, 24]), allow_ws=True, allow_utf8=True)
                    if len((cur_s + lit).encode("utf-8")) > 160:
                        lit = "!"
                    cur_s = cur_s + lit
                    chain.append(("concat_lit", (lit,)))
                elif cop == "drop_prefix":
                    p = _pick_relevant_affix(rng, cur_s, True)
                    cur_s = ref.roc_drop_prefix(cur_s, p)
                    chain.append(("drop_prefix", (p,)))
                elif cop == "drop_suffix":
                    sf = _pick_relevant_affix(rng, cur_s, False)
                    cur_s = ref.roc_drop_suffix(cur_s, sf)
                    chain.append(("drop_suffix", (sf,)))
                else:
                    if cop == "trim":
                        cur_s = ref.roc_trim(cur_s)
                    elif cop == "trim_start":
                        cur_s = ref.roc_trim_start(cur_s)
                    elif cop == "trim_end":
                        cur_s = ref.roc_trim_end(cur_s)
                    elif cop == "ascii_lower":
                        cur_s = ref.roc_ascii_lower(cur_s)
                    elif cop == "ascii_upper":
                        cur_s = ref.roc_ascii_upper(cur_s)
                    chain.append((cop, ()))
            add_step("unique_chain", (src, chain))

    # 3. Watch earlier snapshots + final result to enforce aliasing / snapshot isolation!
    watch: list[str] = []
    if live_vars:
        watch.append(live_vars[0])
        if len(live_vars) > 2:
            watch.append(live_vars[len(live_vars) // 2])
        if live_vars[-1] not in watch:
            watch.append(live_vars[-1])
        # Pick 1-2 extra random live bindings
        for cand in rng.sample(live_vars, min(2, len(live_vars))):
            if cand not in watch:
                watch.append(cand)

    # 4. Predicate probes (starts_with, ends_with, contains, caseless_eq)
    pred_probes: list[tuple[str, str, str]] = []
    for _ in range(rng.randint(3, 5)):
        pop = rng.choice(["starts_with", "ends_with", "contains", "caseless_eq"])
        v = rng.choice(watch)
        sv = env[v]
        if pop == "starts_with":
            probe = _pick_relevant_affix(rng, sv, True)
        elif pop == "ends_with":
            probe = _pick_relevant_affix(rng, sv, False)
        elif pop == "contains":
            probe = _pick_relevant_delim(rng, sv)
        else:
            probe = ref.roc_ascii_upper(sv) if rng.random() < 0.55 else _build_exact_byte_str(rng, rng.choice([0, 4, 24]), allow_ws=False, allow_utf8=True)
        pred_probes.append((pop, v, probe))

    # 5. Pairwise equality checks (including self-equality and cross-snapshot equality)
    eq_pairs: list[tuple[str, str]] = []
    all_obs = watch + [s for s in static_refs if s not in watch]
    for _ in range(min(3, len(all_obs))):
        a = rng.choice(all_obs)
        b = rng.choice(all_obs)
        if (a, b) not in eq_pairs:
            eq_pairs.append((a, b))

    return StrCase(
        steps=steps,
        watch_vars=watch,
        static_refs=static_refs,
        pred_probes=pred_probes,
        eq_pairs=eq_pairs,
    )


# --------------------------------------------------------------------------------------------- Compositional Iter DAG generator

MAP_FNS_BY_IN: dict[str, list[tuple[str, str]]] = {
    "U8": [("u8_to_u64", "U64"), ("u8_inc_u8", "U8"), ("u8_to_str", "Str")],
    "U64": [("u64_add_cap", "U64"), ("u64_mul2_add1", "U64"), ("u64_to_str", "Str"), ("u64_to_pair", "PairU64Str")],
    "Str": [("str_append_cap", "Str"), ("str_prefix_cap", "Str"), ("str_len_u64", "U64"), ("str_to_pair", "PairStrU64"), ("str_trim_upper", "Str")],
    "PairU64Str": [("pair_u64_str_to_str", "Str"), ("pair_u64_str_to_u64", "U64"), ("pair_u64_str_swap", "PairStrU64")],
    "PairStrU64": [("pair_str_u64_to_str", "Str"), ("pair_str_u64_to_u64", "U64")],
    "PairU64U64": [("pair_u64_u64_sum", "U64"), ("pair_u64_u64_to_str", "Str")],
    "ListU64": [("list_u64_len", "U64"), ("list_u64_sum", "U64"), ("list_u64_to_str", "Str")],
}

PREDS_BY_TY: dict[str, list[str]] = {
    "U8": ["u8_ascii", "u8_even", "u8_ge_65"],
    "U64": ["u64_even", "u64_gt_cap", "u64_mod3_nz"],
    "Str": ["str_nonempty", "str_contains_pre", "str_len_le_cap", "str_len_odd"],
    "PairU64Str": ["pair_u64_str_even", "pair_u64_str_nonempty"],
    "PairStrU64": ["pair_str_u64_even"],
    "PairU64U64": ["pair_u64_u64_lt"],
    "ListU64": ["list_u64_nonempty"],
}

# (fn_kind, ok_ty, err_ty)
TRY_FNS_BY_IN: dict[str, list[tuple[str, str, str]]] = {
    "U8": [("u8_try_u64", "U64", "U8")],
    "U64": [("u64_try_str", "Str", "U64"), ("u64_try_u64", "U64", "U64")],
    "Str": [("str_try_u64", "U64", "Str"), ("str_try_str", "Str", "Str")],
    "PairU64Str": [("pair_u64_str_try_str", "Str", "U64")],
    "PairU64U64": [("pair_u64_u64_try_u64", "U64", "U64")],
    "ListU64": [("list_u64_try_u64", "U64", "U64")],
}

WITH_INDEX_OUT: dict[str, str] = {
    "U64": "PairU64U64",
    "Str": "PairU64Str",
}


def _rand_iter_elem(rng: random.Random, ty: str) -> Any:
    if ty == "U64":
        return rng.choice([0, 1, 2, 3, 4, 5, 7, 10, rng.randint(0, 25)])
    if ty == "U8":
        return rng.choice([0, 32, 65, 97, 127, 128, 195, 240, 255, rng.randint(0, 255)])
    if ty == "Str":
        return _build_exact_byte_str(rng, rng.choice([0, 1, 4, 12, 23, 24, 28]), allow_ws=True, allow_utf8=True)
    if ty == "PairU64Str":
        return (_rand_iter_elem(rng, "U64"), _rand_iter_elem(rng, "Str"))
    if ty == "PairStrU64":
        return (_rand_iter_elem(rng, "Str"), _rand_iter_elem(rng, "U64"))
    if ty == "PairU64U64":
        return (_rand_iter_elem(rng, "U64"), _rand_iter_elem(rng, "U64"))
    if ty == "ListU64":
        n = rng.choice([0, 1, 2, 3])
        return [_rand_iter_elem(rng, "U64") for _ in range(n)]
    raise ValueError(f"unknown elem ty: {ty}")


def _gen_iter_source(rng: random.Random, idx: int) -> tuple[IterSource, str, tuple[Any, ...], str]:
    """Build a source container + initial IterStep spec `(source, op, args, elem_ty)`."""
    skind = rng.choices(
        ["list_u64", "list_str", "list_list", "str_utf8", "str_slice_utf8", "dict", "set_u64", "set_str", "custom", "range", "single"],
        weights=[14, 14, 8, 14, 10, 12, 8, 8, 10, 10, 6],
    )[0]
    sname = f"src{idx}"

    if skind == "list_u64":
        xs = [_rand_iter_elem(rng, "U64") for _ in range(rng.choice([0, 1, 3, 5, 7]))]
        src = IterSource(sname, "list", "U64", xs)
        op = rng.choice(["list_iter", "list_iter_rev"])
        return src, op, (sname,), "U64"
    if skind == "list_str":
        xs = [_rand_iter_elem(rng, "Str") for _ in range(rng.choice([0, 1, 3, 5]))]
        src = IterSource(sname, "list", "Str", xs)
        op = rng.choice(["list_iter", "list_iter_rev"])
        return src, op, (sname,), "Str"
    if skind == "list_list":
        xs = [_rand_iter_elem(rng, "ListU64") for _ in range(rng.choice([0, 1, 3, 4]))]
        src = IterSource(sname, "list", "ListU64", xs)
        op = rng.choice(["list_iter", "list_iter_rev"])
        return src, op, (sname,), "ListU64"
    if skind in ("str_utf8", "str_slice_utf8"):
        tlen = rng.choice([0, 1, 6, 23, 24, 30])
        sval = _build_exact_byte_str(rng, tlen, allow_ws=True, allow_utf8=True)
        if skind == "str_slice_utf8":
            sval = " \t" + sval + "\n "
        src = IterSource(sname, "str", "U8", sval)
        op = "str_iter_utf8" if skind == "str_utf8" else "str_slice_iter_utf8"
        return src, op, (sname,), "U8"
    if skind == "dict":
        n = rng.choice([0, 1, 3, 5, 6])
        pairs = [(_rand_iter_elem(rng, "U64") % 5, _rand_iter_elem(rng, "Str")) for _ in range(n)]
        src = IterSource(sname, "dict", "PairU64Str", pairs)
        op = rng.choice(["dict_iter", "dict_iter_rev"])
        return src, op, (sname,), "PairU64Str"
    if skind == "set_u64":
        items = [_rand_iter_elem(rng, "U64") % 6 for _ in range(rng.choice([0, 1, 4, 6]))]
        src = IterSource(sname, "set", "U64", items)
        op = rng.choice(["set_iter", "set_iter_rev"])
        return src, op, (sname,), "U64"
    if skind == "set_str":
        pool = [_rand_iter_elem(rng, "Str") for _ in range(4)]
        items = [rng.choice(pool) for _ in range(rng.choice([0, 1, 4, 6]))]
        src = IterSource(sname, "set", "Str", items)
        op = rng.choice(["set_iter", "set_iter_rev"])
        return src, op, (sname,), "Str"
    if skind == "custom":
        ety = rng.choice(["U64", "Str"])
        xs = [_rand_iter_elem(rng, ety) for _ in range(rng.choice([0, 1, 3, 5]))]
        src = IterSource(sname, "list", ety, xs)
        announce = rng.choice([True, False])
        return src, "iter_custom", (sname, announce), ety
    if skind == "range":
        lo = rng.choice([0, 1, 2, 5])
        hi = rng.choice([0, 2, 5, 8, 12])
        inclusive = rng.choice([True, False])
        rev = rng.choice([True, False])
        stride = rng.choice([1, 1, 2, 3])
        # Dummy small list source not needed; emit range directly with no container source
        src = IterSource(sname, "list", "U64", [lo, hi])
        return src, "range_iter", (lo, hi, inclusive, rev, stride), "U64"
    # single
    ety = rng.choice(["U64", "Str", "PairU64Str"])
    val = _rand_iter_elem(rng, ety)
    src = IterSource(sname, "str", "U8", _build_exact_byte_str(rng, 24, allow_ws=False, allow_utf8=True))
    return src, "iter_single", (val,), ety


def _gen_iter_case(rng: random.Random) -> IterCase:
    # Heap captures used by closures inside Iter adapters.
    cap_str = _build_exact_byte_str(rng, rng.choice([24, 26, 32]), allow_ws=True, allow_utf8=True)
    cap_list = [rng.randint(1, 20) for _ in range(rng.randint(2, 5))]
    cap_prefix = rng.choice(["p:", "é-", "🚀", "hd_"])

    sources: list[IterSource] = []
    steps: list[IterStep] = []
    env: dict[str, IterVal] = {}
    src_map: dict[str, IterSource] = {}

    case_stub = IterCase(cap_str=cap_str, cap_list=cap_list, cap_prefix=cap_prefix, sources=sources, steps=steps, consumers=[])

    def add_step(elem_ty: str, op: str, args: tuple[Any, ...]) -> str:
        v = f"it{len(steps)}"
        st = IterStep(v, elem_ty, op, args)
        iv = ref.eval_iter_step(env, src_map, case_stub, st)
        env[v] = iv
        steps.append(st)
        return v

    # 1. Generate 1-2 root iterators (2 allows Iter.concat + multi-branch DAGs).
    n_roots = rng.choices([1, 2], weights=[40, 60])[0]
    for ri in range(n_roots):
        src, op, args, ety = _gen_iter_source(rng, ri)
        # Only attach source container when actually referenced by op
        if op not in ("range_iter", "iter_single"):
            sources.append(src)
            src_map[src.name] = src
        add_step(ety, op, args)

    # 2. Compose 3-6 lazy Iter adapters, deliberately allowing branching off earlier `it_j`!
    n_adapters = rng.randint(3, 6)
    for _ in range(n_adapters):
        # Usually extend the latest iterator, sometimes branch off an earlier one to form a DAG!
        if len(steps) >= 2 and rng.random() < 0.35:
            parent_v = rng.choice([st.out_var for st in steps])
        else:
            parent_v = steps[-1].out_var
        p_iv = env[parent_v]
        pty = p_iv.elem_ty

        # Collect legal adapters for `pty`
        cands: list[tuple[str, int]] = [
            ("take_first", 12),
            ("drop_first", 10),
            ("step_by", 10),
            ("prepended", 8),
            ("append", 8),
            ("iter_id", 4),
        ]
        if pty in MAP_FNS_BY_IN:
            cands.append(("map", 18))
        if pty in PREDS_BY_TY:
            cands.append(("keep_if", 14))
            cands.append(("drop_if", 12))
        if pty in TRY_FNS_BY_IN:
            cands.append(("keep_oks", 12))
            cands.append(("keep_errs", 10))
        if pty in WITH_INDEX_OUT:
            cands.append(("with_index", 10))
        same_ty_vars = [v for v, iv in env.items() if iv.elem_ty == pty and len(iv.items) + len(p_iv.items) <= 30]
        if same_ty_vars:
            cands.append(("concat", 12))

        aop = rng.choices([c for c, _ in cands], weights=[w for _, w in cands])[0]

        if aop == "map":
            fn_kind, out_ty = rng.choice(MAP_FNS_BY_IN[pty])
            add_step(out_ty, "map", (parent_v, fn_kind))
        elif aop in ("keep_if", "drop_if"):
            pk = rng.choice(PREDS_BY_TY[pty])
            add_step(pty, aop, (parent_v, pk))
        elif aop == "keep_oks":
            fk, ok_ty, _err_ty = rng.choice(TRY_FNS_BY_IN[pty])
            add_step(ok_ty, "keep_oks", (parent_v, fk))
        elif aop == "keep_errs":
            fk, _ok_ty, err_ty = rng.choice(TRY_FNS_BY_IN[pty])
            add_step(err_ty, "keep_errs", (parent_v, fk))
        elif aop == "take_first":
            n = rng.choice([0, 1, 2, 3, 5, 12])
            add_step(pty, "take_first", (parent_v, n))
        elif aop == "drop_first":
            n = rng.choice([0, 1, 2, 3, 12])
            add_step(pty, "drop_first", (parent_v, n))
        elif aop == "step_by":
            stride = rng.choice([0, 1, 2, 3])
            add_step(pty, "step_by", (parent_v, stride))
        elif aop == "with_index":
            add_step(WITH_INDEX_OUT[pty], "with_index", (parent_v,))
        elif aop in ("prepended", "append"):
            add_step(pty, aop, (parent_v, _rand_iter_elem(rng, pty)))
        elif aop == "concat":
            other_v = rng.choice(same_ty_vars)
            add_step(pty, "concat", (parent_v, other_v))
        else:
            add_step(pty, "iter_id", (parent_v,))

    # 3. Pick 3-5 consumers across tips AND intermediate bindings (testing multi-use & short-circuiting!).
    consumers: list[IterConsumer] = []
    # Always check `len_if_known` + materialize the final iterator.
    tip = steps[-1].out_var
    consumers.append(IterConsumer("len_if_known", tip))
    consumers.append(IterConsumer(rng.choice(["list_from_iter", "iter_collect_list"]), tip))

    # Pick 2-4 more consumers across tip and earlier bindings (multi-use!).
    all_its = [st.out_var for st in steps]
    targets = [tip] + rng.sample(all_its, min(3, len(all_its)))
    for it_v in targets:
        iv = env[it_v]
        ty = iv.elem_ty
        ccands: list[str] = ["len_if_known", "list_from_iter", "iter_collect_list", "iter_fold_str", "iter_first", "iter_next_peek", "for_fold_until", "for_count"]
        if ty in PREDS_BY_TY:
            ccands += ["for_find_first", "for_any", "for_all"]
        if ty == "U64":
            ccands += ["iter_sum", "iter_min", "iter_max"]
            if len(iv.items) <= 18:
                ccands.append("iter_product")
        if ty == "U8":
            ccands.append("u8_from_utf8_lossy")
        if ty in ("PairU64Str", "PairStrU64", "PairU64U64"):
            ccands.append("dict_from_iter")
        if ty in ("U64", "U8", "Str", "PairU64Str", "PairStrU64", "PairU64U64"):
            ccands.append("set_from_iter")

        ck = rng.choice(ccands)
        cargs: tuple[Any, ...] = ()
        if ck in ("for_find_first", "for_any", "for_all"):
            cargs = (rng.choice(PREDS_BY_TY[ty]),)
        elif ck == "for_fold_until":
            cargs = (rng.choice([0, 1, 2, 4]),)
        cons = IterConsumer(ck, it_v, cargs)
        if cons not in consumers:
            consumers.append(cons)

    return IterCase(
        cap_str=cap_str,
        cap_list=cap_list,
        cap_prefix=cap_prefix,
        sources=sources,
        steps=steps,
        consumers=consumers,
    )


# --------------------------------------------------------------------------------------------- Program generation

def generate(seed: int, suite: str = "all", cases: int = 6) -> Prog:
    rng = random.Random(seed)
    static_strs: list[StaticStr] = []

    if suite in ("all", "str"):
        # Emit 5 top-level compile-time static Str constants hitting key lengths & UTF-8.
        fixed_lens = [0, 23, 24, 48]
        for idx, flen in enumerate(fixed_lens):
            static_strs.append(
                StaticStr(f"sc{idx}", _build_exact_byte_str(rng, flen, allow_ws=True, allow_utf8=True))
            )
        static_strs.append(
            StaticStr("sc4", " \t" + _build_exact_byte_str(rng, rng.choice([1, 22, 25]), allow_ws=False, allow_utf8=True) + "\r\n")
        )

    str_cases: list[StrCase] = []
    iter_cases: list[IterCase] = []

    if suite == "str":
        n_str, n_iter = cases, 0
    elif suite == "iter":
        n_str, n_iter = 0, cases
    else:
        n_str = (cases + 1) // 2
        n_iter = cases - n_str

    for _ in range(n_str):
        str_cases.append(_gen_str_case(rng, static_strs))
    for _ in range(n_iter):
        iter_cases.append(_gen_iter_case(rng))

    # Drop unreferenced static strings so generated apps stay lean.
    used_sc: set[str] = set()
    for c in str_cases:
        used_sc.update(c.static_refs)
        for st in c.steps:
            if st.op == "static":
                used_sc.add(st.args[0])
    static_strs = [ss for ss in static_strs if ss.name in used_sc]

    return Prog(static_strs=static_strs, str_cases=str_cases, iter_cases=iter_cases)


# --------------------------------------------------------------------------------------------- Roc emitter helpers

PREAMBLE = """fmt_bool : Bool -> Str
fmt_bool = |b| if b "T" else "F"

hex_nib : U8 -> U8
hex_nib = |n| if n < 10.U8 (48.U8 + n) else (87.U8 + n)

esc_str : Str -> Str
esc_str = |s| {
\tvar $out = [34.U8]
\tfor b in Str.iter_utf8(s) {
\t\tif b == 92.U8 {
\t\t\t$out = List.append(List.append($out, 92.U8), 92.U8)
\t\t} else if b == 34.U8 {
\t\t\t$out = List.append(List.append($out, 92.U8), 34.U8)
\t\t} else if b == 10.U8 {
\t\t\t$out = List.append(List.append($out, 92.U8), 110.U8)
\t\t} else if b == 13.U8 {
\t\t\t$out = List.append(List.append($out, 92.U8), 114.U8)
\t\t} else if b == 9.U8 {
\t\t\t$out = List.append(List.append($out, 92.U8), 116.U8)
\t\t} else if b < 32.U8 or b == 127.U8 {
\t\t\t$out = List.append(List.append(List.append(List.append($out, 92.U8), 120.U8), hex_nib(b // 16.U8)), hex_nib(b % 16.U8))
\t\t} else {
\t\t\t$out = List.append($out, b)
\t\t}
\t}
\tStr.from_utf8_lossy(List.append($out, 34.U8))
}

cmp_utf8 : Str, Str -> [Before, Same, After]
cmp_utf8 = |a, b| {
\tab = Str.to_utf8(a)
\tbb = Str.to_utf8(b)
\tal = List.len(ab)
\tbl = List.len(bb)
\tlim = if al < bl al else bl
\tvar $i = 0.U64
\twhile $i < lim {
\t\tx = List.get(ab, $i).ok_or(0.U8)
\t\ty = List.get(bb, $i).ok_or(0.U8)
\t\tif x < y {
\t\t\treturn Before
\t\t} else if x > y {
\t\t\treturn After
\t\t}
\t\t$i = $i + 1.U64
\t}
\tif al < bl Before else if al > bl After else Same
}

sort_strs : List(Str) -> List(Str)
sort_strs = |xs| List.sort_with(xs, cmp_utf8)

fmt_u64 : U64 -> Str
fmt_u64 = |n| n.to_str()

fmt_u8 : U8 -> Str
fmt_u8 = |n| n.to_str()

fmt_pair_u64_str : (U64, Str) -> Str
fmt_pair_u64_str = |(a, b)| Str.join_with(["(", a.to_str(), ",", esc_str(b), ")"], "")

fmt_pair_str_u64 : (Str, U64) -> Str
fmt_pair_str_u64 = |(a, b)| Str.join_with(["(", esc_str(a), ",", b.to_str(), ")"], "")

fmt_pair_u64_u64 : (U64, U64) -> Str
fmt_pair_u64_u64 = |(a, b)| Str.join_with(["(", a.to_str(), ",", b.to_str(), ")"], "")

fmt_list_u64 : List(U64) -> Str
fmt_list_u64 = |xs| Str.join_with(["[", Str.join_with(List.map(xs, fmt_u64), ","), "]"], "")

fmt_utf8_prob : Str.Utf8Problem -> Str
fmt_utf8_prob = |p| match p {
\tInvalidStartByte => "InvalidStartByte"
\tUnexpectedEndOfSequence => "UnexpectedEndOfSequence"
\tExpectedContinuation => "ExpectedContinuation"
\tOverlongEncoding => "OverlongEncoding"
\tCodepointTooLarge => "CodepointTooLarge"
\tEncodesSurrogateHalf => "EncodesSurrogateHalf"
}

check_str_inv : Str -> Bool
check_str_inv = |s| {
\tbs = Str.to_utf8(s)
\tlen_ok = Str.count_utf8_bytes(s) == List.len(bs)
\temp_ok = Str.is_empty(s) == (Str.count_utf8_bytes(s) == 0.U64)
\trt_ok = match Str.from_utf8(bs) {
\t\tOk(rt) => Str.is_eq(rt, s) and Str.is_eq(s, rt)
\t\tErr(_) => Bool.False
\t}
\tlossy_ok = Str.is_eq(Str.from_utf8_lossy(bs), s)
\tlen_ok and emp_ok and rt_ok and lossy_ok
}
"""


def _fmt_fn_name(ty: str) -> str:
    return {
        "U64": "fmt_u64",
        "U8": "fmt_u8",
        "Str": "esc_str",
        "PairU64Str": "fmt_pair_u64_str",
        "PairStrU64": "fmt_pair_str_u64",
        "PairU64U64": "fmt_pair_u64_u64",
        "ListU64": "fmt_list_u64",
    }[ty]


# --------------------------------------------------------------------------------------------- Str case emission

def _emit_str_pat_arm(arm: StrPatArm) -> str:
    if arm.kind == "exact":
        return f"\t\t{roc_string(arm.prefix)} => {roc_string(arm.tag)}"
    # Build interpolation pattern literal
    pat_parts = [_roc_str_body(arm.prefix)]
    cap_names: list[str] = []
    for idx, (keep, delim) in enumerate(zip(arm.capture_mask, arm.delims)):
        if keep:
            cname = f"p_c{idx}"
            cap_names.append(cname)
            pat_parts.append(f"${{{cname}}}")
        else:
            pat_parts.append("${_}")
        pat_parts.append(_roc_str_body(delim))
    pat_lit = '"' + "".join(pat_parts) + '"'
    if not cap_names:
        rhs = roc_string(arm.tag)
    else:
        joined = f'Str.join_with([{", ".join(cap_names)}], "|")'
        rhs = f'Str.concat({roc_string(arm.tag + ":")}, {joined})'
    return f"\t\t{pat_lit} => {rhs}"


def _emit_str_step(step: StrStep, body: list[str], note_vars: list[str]) -> None:
    v = step.out_var
    op = step.op
    a = step.args

    if op == "static":
        body.append(f"\t{v} = {a[0]}")
    elif op == "runtime":
        body.append(f"\t{v} = {roc_runtime_str(a[0])}")
    elif op == "with_capacity":
        cap, init_s = a
        body.append(f"\t{v} = Str.concat(Str.with_capacity({cap}.U64 + z), {roc_runtime_str(init_s)})")
    elif op == "from_utf8_lossy":
        body.append(f"\t{v} = Str.from_utf8_lossy({roc_runtime_bytes(a[0])})")
    elif op == "from_utf8":
        bs, fallback = a
        nv = f"n_{v}"
        body.append(f"\t{v}_pair = match Str.from_utf8({roc_runtime_bytes(bs)}) {{")
        body.append(f'\t\tOk(ok_s) => (ok_s, Str.join_with(["utf8({v})=Ok(", Str.count_utf8_bytes(ok_s).to_str(), ")"], ""))')
        body.append(
            f'\t\tErr(BadUtf8({{ problem, index }})) => ({roc_runtime_str(fallback)}, '
            f'Str.join_with(["utf8({v})=Err(", fmt_utf8_prob(problem), "@", index.to_str(), ")"], ""))'
        )
        body.append("\t}")
        body.append(f"\t{v} = {v}_pair.0")
        body.append(f"\t{nv} = {v}_pair.1")
        note_vars.append(nv)
    elif op == "concat":
        body.append(f"\t{v} = Str.concat({a[0]}, {a[1]})")
    elif op == "concat_lit":
        body.append(f"\t{v} = Str.concat({a[0]}, {roc_runtime_str(a[1])})")
    elif op == "with_prefix":
        body.append(f"\t{v} = Str.with_prefix({a[0]}, {roc_runtime_str(a[1])})")
    elif op == "repeat":
        body.append(f"\t{v} = Str.repeat({a[0]}, {a[1]}.U64 + z)")
    elif op == "trim":
        body.append(f"\t{v} = Str.trim({a[0]})")
    elif op == "trim_start":
        body.append(f"\t{v} = Str.trim_start({a[0]})")
    elif op == "trim_end":
        body.append(f"\t{v} = Str.trim_end({a[0]})")
    elif op == "drop_prefix":
        body.append(f"\t{v} = Str.drop_prefix({a[0]}, {roc_runtime_str(a[1])})")
    elif op == "drop_suffix":
        body.append(f"\t{v} = Str.drop_suffix({a[0]}, {roc_runtime_str(a[1])})")
    elif op == "drop_prefix_caseless":
        src_v, prefix, fallback = a
        nv = f"n_{v}"
        body.append(f"\t{v}_pair = match Str.drop_prefix_caseless_ascii({src_v}, {roc_runtime_str(prefix)}) {{")
        body.append(f'\t\tOk(rest) => (rest, Str.join_with(["dpc({v})=Ok(", Str.count_utf8_bytes(rest).to_str(), ")"], ""))')
        body.append(f'\t\tErr(NotFound) => ({roc_runtime_str(fallback)}, "dpc({v})=NF")')
        body.append("\t}")
        body.append(f"\t{v} = {v}_pair.0")
        body.append(f"\t{nv} = {v}_pair.1")
        note_vars.append(nv)
    elif op in ("drop_first_bytes", "drop_last_bytes"):
        src_v, count, fallback = a
        nv = f"n_{v}"
        tag = "dfb" if op == "drop_first_bytes" else "dlb"
        body.append(f"\t{v}_pair = match Str.{op}({src_v}, {count}.U64 + z) {{")
        body.append(f'\t\tOk(res) => (res, Str.join_with(["{tag}({v})=Ok(", Str.count_utf8_bytes(res).to_str(), ")"], ""))')
        body.append(f'\t\tErr(BadUtf8) => ({roc_runtime_str(fallback)}, "{tag}({v})=BadUtf8")')
        body.append("\t}")
        body.append(f"\t{v} = {v}_pair.0")
        body.append(f"\t{nv} = {v}_pair.1")
        note_vars.append(nv)
    elif op == "split_join":
        src_v, delim, join_sep = a
        nv = f"n_{v}"
        body.append(f"\t{v}_parts = Str.split_on({src_v}, {roc_runtime_str(delim)})")
        body.append(f'\t{nv} = Str.concat("sp({v})=", List.len({v}_parts).to_str())')
        body.append(f"\t{v} = Str.join_with({v}_parts, {roc_runtime_str(join_sep)})")
        note_vars.append(nv)
    elif op in ("split_first", "split_last"):
        src_v, delim, pick_after, fallback = a
        nv = f"n_{v}"
        tag = "sf" if op == "split_first" else "sl"
        pick = "after" if pick_after else "before"
        body.append(f"\t{v}_pair = match Str.{op}({src_v}, {roc_runtime_str(delim)}) {{")
        body.append(
            f'\t\tOk({{ before, after }}) => ({pick}, '
            f'Str.join_with(["{tag}({v})=Ok(", Str.count_utf8_bytes(before).to_str(), ",", Str.count_utf8_bytes(after).to_str(), ")"], ""))'
        )
        body.append(f'\t\tErr(NotFound) => ({roc_runtime_str(fallback)}, "{tag}({v})=NF")')
        body.append("\t}")
        body.append(f"\t{v} = {v}_pair.0")
        body.append(f"\t{nv} = {v}_pair.1")
        note_vars.append(nv)
    elif op in ("replace_each", "replace_first", "replace_last"):
        body.append(f"\t{v} = Str.{op}({a[0]}, {roc_runtime_str(a[1])}, {roc_runtime_str(a[2])})")
    elif op == "ascii_lower":
        body.append(f"\t{v} = Str.with_ascii_lowercased({a[0]})")
    elif op == "ascii_upper":
        body.append(f"\t{v} = Str.with_ascii_uppercased({a[0]})")
    elif op == "reserve":
        body.append(f"\t{v} = Str.reserve({a[0]}, {a[1]}.U64 + z)")
    elif op == "release_excess_capacity":
        body.append(f"\t{v} = Str.release_excess_capacity({a[0]})")
    elif op == "utf8_roundtrip":
        body.append(f"\t{v} = Str.from_utf8_lossy(Str.to_utf8({a[0]}))")
    elif op == "interpolate":
        segs, var_names = a
        parts = [_roc_str_body(segs[0])]
        for vn, seg in zip(var_names, segs[1:]):
            parts.append(f"${{{vn}}}")
            parts.append(_roc_str_body(seg))
        body.append(f'\t{v} = "' + "".join(parts) + '"')
    elif op == "pattern_match":
        src_v, arms, default_val = a
        body.append(f"\t{v} = match {src_v} {{")
        for arm in arms:
            body.append(_emit_str_pat_arm(arm))
        body.append(f"\t\t_ => {roc_runtime_str(default_val)}")
        body.append("\t}")
    elif op == "unique_chain":
        src_v, chain_ops = a
        body.append(f"\t{v} = {{")
        body.append(f"\t\tvar $u = {src_v}")
        for cop, cargs in chain_ops:
            if cop == "reserve":
                body.append(f"\t\t$u = Str.reserve($u, {cargs[0]}.U64 + z)")
            elif cop == "concat_lit":
                body.append(f"\t\t$u = Str.concat($u, {roc_runtime_str(cargs[0])})")
            elif cop == "trim":
                body.append("\t\t$u = Str.trim($u)")
            elif cop == "trim_start":
                body.append("\t\t$u = Str.trim_start($u)")
            elif cop == "trim_end":
                body.append("\t\t$u = Str.trim_end($u)")
            elif cop == "ascii_lower":
                body.append("\t\t$u = Str.with_ascii_lowercased($u)")
            elif cop == "ascii_upper":
                body.append("\t\t$u = Str.with_ascii_uppercased($u)")
            elif cop == "drop_prefix":
                body.append(f"\t\t$u = Str.drop_prefix($u, {roc_runtime_str(cargs[0])})")
            elif cop == "drop_suffix":
                body.append(f"\t\t$u = Str.drop_suffix($u, {roc_runtime_str(cargs[0])})")
            elif cop == "release_excess_capacity":
                body.append("\t\t$u = Str.release_excess_capacity($u)")
            else:
                raise ValueError(f"unknown unique_chain op: {cop}")
        body.append("\t\t$u")
        body.append("\t}")
    else:
        raise ValueError(f"unknown StrStep op: {op}")


# --------------------------------------------------------------------------------------------- Iter case emission

def _emit_map_lambda(fn_kind: str) -> str:
    if fn_kind == "u8_to_u64":
        return "|b| b.to_u64() + Str.count_utf8_bytes(cap_str)"
    if fn_kind == "u8_inc_u8":
        return "|b| if b == 255.U8 0.U8 else (b + 1.U8)"
    if fn_kind == "u8_to_str":
        return "|b| Str.concat(cap_pre, b.to_str())"
    if fn_kind == "u64_add_cap":
        return "|x| x + Str.count_utf8_bytes(cap_str) + List.len(cap_list)"
    if fn_kind == "u64_mul2_add1":
        return "|x| x * 2.U64 + 1.U64"
    if fn_kind == "u64_to_str":
        return '|x| Str.join_with([cap_pre, ":", x.to_str(), ":", Str.with_ascii_lowercased(cap_str)], "")'
    if fn_kind == "u64_to_pair":
        return "|x| (x + List.len(cap_list), Str.concat(cap_pre, x.to_str()))"
    if fn_kind == "str_append_cap":
        return '|s| Str.join_with([s, "|", cap_str], "")'
    if fn_kind == "str_prefix_cap":
        return "|s| Str.concat(cap_pre, s)"
    if fn_kind == "str_len_u64":
        return "|s| Str.count_utf8_bytes(s) + List.len(cap_list)"
    if fn_kind == "str_to_pair":
        return "|s| (s, Str.count_utf8_bytes(s) + Str.count_utf8_bytes(cap_str))"
    if fn_kind == "str_trim_upper":
        return "|s| Str.with_ascii_uppercased(Str.trim(s))"
    if fn_kind == "pair_u64_str_to_str":
        return '|(k, v)| Str.join_with([k.to_str(), "=", v, "|", cap_pre], "")'
    if fn_kind == "pair_u64_str_to_u64":
        return "|(k, v)| k + Str.count_utf8_bytes(v) + List.len(cap_list)"
    if fn_kind == "pair_u64_str_swap":
        return "|(k, v)| (v, k + Str.count_utf8_bytes(cap_str))"
    if fn_kind == "pair_str_u64_to_str":
        return '|(k, v)| Str.join_with([k, ":", v.to_str(), ":", cap_pre], "")'
    if fn_kind == "pair_str_u64_to_u64":
        return "|(k, v)| v + Str.count_utf8_bytes(k)"
    if fn_kind == "pair_u64_u64_sum":
        return "|(a, b)| a + b + List.len(cap_list)"
    if fn_kind == "pair_u64_u64_to_str":
        return '|(a, b)| Str.join_with([cap_pre, a.to_str(), "+", b.to_str()], "")'
    if fn_kind == "list_u64_len":
        return "|xs| List.len(xs) + Str.count_utf8_bytes(cap_str)"
    if fn_kind == "list_u64_sum":
        return "|xs| List.fold(xs, 0.U64, |acc, n| acc + n) + List.len(cap_list)"
    if fn_kind == "list_u64_to_str":
        return '|xs| Str.join_with([cap_pre, "#", List.len(xs).to_str(), ":", Str.trim(cap_str)], "")'
    raise ValueError(f"unknown map fn_kind: {fn_kind}")


def _emit_pred_lambda(pred_kind: str) -> str:
    if pred_kind == "u8_ascii":
        return "|b| b < 128.U8"
    if pred_kind == "u8_even":
        return "|b| (b % 2.U8) == 0.U8"
    if pred_kind == "u8_ge_65":
        return "|b| b >= 65.U8"
    if pred_kind == "u64_even":
        return "|x| (x % 2.U64) == 0.U64"
    if pred_kind == "u64_gt_cap":
        return "|x| x > (List.len(cap_list) % 4.U64)"
    if pred_kind == "u64_mod3_nz":
        return "|x| (x % 3.U64) != 0.U64"
    if pred_kind == "str_nonempty":
        return "|s| Str.count_utf8_bytes(s) > 0.U64"
    if pred_kind == "str_contains_pre":
        return "|s| Str.contains(s, cap_pre)"
    if pred_kind == "str_len_le_cap":
        return "|s| Str.count_utf8_bytes(s) <= Str.count_utf8_bytes(cap_str)"
    if pred_kind == "str_len_odd":
        return "|s| (Str.count_utf8_bytes(s) % 2.U64) == 1.U64"
    if pred_kind == "pair_u64_str_even":
        return "|(k, _)| (k % 2.U64) == 0.U64"
    if pred_kind == "pair_u64_str_nonempty":
        return "|(_, v)| Str.count_utf8_bytes(v) > 0.U64"
    if pred_kind == "pair_str_u64_even":
        return "|(_, v)| (v % 2.U64) == 0.U64"
    if pred_kind == "pair_u64_u64_lt":
        return "|(a, b)| a < b"
    if pred_kind == "list_u64_nonempty":
        return "|xs| List.len(xs) > 0.U64"
    raise ValueError(f"unknown pred_kind: {pred_kind}")


def _emit_pred_expr(pred_kind: str, item_var: str) -> str:
    return f"({_emit_pred_lambda(pred_kind)})({item_var})"


def _emit_try_lambda(fn_kind: str) -> str:
    if fn_kind == "u8_try_u64":
        return "|b| if b < 128.U8 Ok(b.to_u64() + List.len(cap_list)) else Err(b)"
    if fn_kind == "u64_try_str":
        return "|x| if (x % 2.U64) == 0.U64 Ok(Str.concat(cap_pre, x.to_str())) else Err(x + Str.count_utf8_bytes(cap_str))"
    if fn_kind == "u64_try_u64":
        return "|x| if x >= 2.U64 Ok(x - 2.U64) else Err(x + 10.U64)"
    if fn_kind == "str_try_u64":
        return "|s| if Str.count_utf8_bytes(s) > 0.U64 Ok(Str.count_utf8_bytes(s) + List.len(cap_list)) else Err(cap_str)"
    if fn_kind == "str_try_str":
        return '|s| if Str.contains(s, cap_pre) Ok(Str.join_with([s, "!", cap_pre], "")) else Err(Str.join_with([cap_pre, "?", s], ""))'
    if fn_kind == "pair_u64_str_try_str":
        return '|(k, v)| if (k % 2.U64) == 0.U64 Ok(Str.join_with([v, ":", k.to_str()], "")) else Err(k + Str.count_utf8_bytes(cap_str))'
    if fn_kind == "pair_u64_u64_try_u64":
        return "|(a, b)| if a <= b Ok(b - a) else Err(a + b)"
    if fn_kind == "list_u64_try_u64":
        return "|xs| if List.len(xs) > 0.U64 Ok(List.fold(xs, 0.U64, |acc, n| acc + n)) else Err(Str.count_utf8_bytes(cap_str))"
    raise ValueError(f"unknown try fn_kind: {fn_kind}")


def _emit_iter_source(src: IterSource, body: list[str]) -> None:
    if src.kind == "list":
        ety_s = roc_type_name(src.elem_ty)
        body.append(f"\t{src.name} : List({ety_s})")
        if not src.value:
            body.append(f"\t{src.name} = List.with_capacity(z)")
        else:
            body.append(f"\t{src.name} = [" + ", ".join(roc_runtime_val(src.elem_ty, x) for x in src.value) + "]")
    elif src.kind == "str":
        body.append(f"\t{src.name} = {roc_runtime_str(src.value)}")
    elif src.kind == "dict":
        body.append(f"\t{src.name} : Dict(U64, Str)")
        if not src.value:
            body.append(f"\t{src.name} = Dict.with_capacity(z)")
        else:
            ps = ", ".join(roc_runtime_val("PairU64Str", p) for p in src.value)
            body.append(f"\t{src.name} = Dict.from_list([{ps}])")
    elif src.kind == "set":
        ety_s = roc_type_name(src.elem_ty)
        body.append(f"\t{src.name} : Set({ety_s})")
        if not src.value:
            body.append(f"\t{src.name} = Set.with_capacity(z)")
        else:
            xs = ", ".join(roc_runtime_val(src.elem_ty, x) for x in src.value)
            body.append(f"\t{src.name} = Set.from_list([{xs}])")
    else:
        raise ValueError(f"unknown IterSource kind: {src.kind}")


def _emit_iter_step(step: IterStep, body: list[str]) -> None:
    v = step.out_var
    op = step.op
    a = step.args
    ety_s = roc_type_name(step.elem_ty)

    body.append(f"\t{v} : Iter({ety_s})")
    if op == "list_iter":
        body.append(f"\t{v} = List.iter({a[0]})")
    elif op == "list_iter_rev":
        body.append(f"\t{v} = List.iter_rev({a[0]})")
    elif op == "str_iter_utf8":
        body.append(f"\t{v} = Str.iter_utf8({a[0]})")
    elif op == "str_slice_iter_utf8":
        body.append(f"\t{v} = Str.iter_utf8(Str.trim({a[0]}))")
    elif op == "dict_iter":
        body.append(f"\t{v} = Dict.iter({a[0]})")
    elif op == "dict_iter_rev":
        body.append(f"\t{v} = Dict.iter_rev({a[0]})")
    elif op == "set_iter":
        body.append(f"\t{v} = Set.iter({a[0]})")
    elif op == "set_iter_rev":
        body.append(f"\t{v} = Set.iter_rev({a[0]})")
    elif op == "iter_single":
        body.append(f"\t{v} = Iter.single({roc_runtime_val(step.elem_ty, a[0])})")
    elif op == "iter_custom":
        src_name, announce = a
        klen_expr = f"Ok(List.len({src_name}))" if announce else "Err(Unknown)"
        body.append(
            f"\t{v} = Iter.custom(0.U64 + z, {klen_expr}, |idx| match List.get({src_name}, idx) "
            f"{{ Ok(item) => Ok((item, idx + 1.U64)), Err(_) => Err(NoMore) }})"
        )
    elif op == "range_iter":
        lo, hi, inclusive, rev, stride = a
        op_tok = "..=" if inclusive else "..<"
        r_expr = f"(({lo}.U64 + z){op_tok}({hi}.U64 + z))"
        if stride != 1:
            r_expr = f"{r_expr}.step_by({stride}.U64 + z)"
        m = "iter_rev" if rev else "iter"
        body.append(f"\t{v} = {r_expr}.{m}()")
    elif op == "iter_id":
        body.append(f"\t{v} = Iter.iter({a[0]})")
    elif op == "map":
        body.append(f"\t{v} = Iter.map({a[0]}, {_emit_map_lambda(a[1])})")
    elif op == "keep_if":
        body.append(f"\t{v} = Iter.keep_if({a[0]}, {_emit_pred_lambda(a[1])})")
    elif op == "drop_if":
        body.append(f"\t{v} = Iter.drop_if({a[0]}, {_emit_pred_lambda(a[1])})")
    elif op == "keep_oks":
        body.append(f"\t{v} = Iter.keep_oks({a[0]}, {_emit_try_lambda(a[1])})")
    elif op == "keep_errs":
        body.append(f"\t{v} = Iter.keep_errs({a[0]}, {_emit_try_lambda(a[1])})")
    elif op == "take_first":
        body.append(f"\t{v} = Iter.take_first({a[0]}, {a[1]}.U64 + z)")
    elif op == "drop_first":
        body.append(f"\t{v} = Iter.drop_first({a[0]}, {a[1]}.U64 + z)")
    elif op == "step_by":
        body.append(f"\t{v} = Iter.step_by({a[0]}, {a[1]}.U64 + z)")
    elif op == "with_index":
        body.append(f"\t{v} = Iter.with_index({a[0]})")
    elif op == "prepended":
        body.append(f"\t{v} = Iter.prepended({a[0]}, {roc_runtime_val(step.elem_ty, a[1])})")
    elif op == "append":
        body.append(f"\t{v} = Iter.append({a[0]}, {roc_runtime_val(step.elem_ty, a[1])})")
    elif op == "concat":
        body.append(f"\t{v} = Iter.concat({a[0]}, {a[1]})")
    else:
        raise ValueError(f"unknown IterStep op: {op}")


def _emit_iter_consumer(
    ci: int,
    cons: IterConsumer,
    ty_map: dict[str, str],
    body: list[str],
) -> str:
    cv = f"c{ci}"
    it_v = cons.it_var
    ty = ty_map[it_v]
    ety_s = roc_type_name(ty)
    ff = _fmt_fn_name(ty)
    k = cons.kind

    if k == "len_if_known":
        body.append(
            f'\t{cv} = match Iter.len_if_known({it_v}) {{ Ok(n) => Str.join_with(["lik({it_v})=Ok(", n.to_str(), ")"], ""), '
            f'Err(Unknown) => "lik({it_v})=Unk" }}'
        )
    elif k == "list_from_iter":
        body.append(
            f'\t{cv} = Str.join_with(["lfi({it_v})=[", Str.join_with(List.map(List.from_iter({it_v}), {ff}), ","), "]"], "")'
        )
    elif k == "iter_collect_list":
        body.append(f"\t{cv}_l : List({ety_s})")
        body.append(f"\t{cv}_l = Iter.collect({it_v})")
        body.append(
            f'\t{cv} = Str.join_with(["cll({it_v})=[", Str.join_with(List.map({cv}_l, {ff}), ","), "]"], "")'
        )
    elif k == "dict_from_iter":
        if ty == "PairU64Str":
            kty, vty, fk, fv = "U64", "Str", "fmt_u64", "esc_str"
        elif ty == "PairStrU64":
            kty, vty, fk, fv = "Str", "U64", "esc_str", "fmt_u64"
        else:
            kty, vty, fk, fv = "U64", "U64", "fmt_u64", "fmt_u64"
        body.append(f"\t{cv}_d : Dict({kty}, {vty})")
        # Alternate between Dict.from_iter and Iter.collect!
        if ci % 2 == 0:
            body.append(f"\t{cv}_d = Dict.from_iter({it_v})")
        else:
            body.append(f"\t{cv}_d = Iter.collect({it_v})")
        body.append(
            f'\t{cv} = Str.join_with(["dfi({it_v})={{", Str.join_with('
            f'sort_strs(List.map(Dict.to_list({cv}_d), |(dk, dv)| Str.join_with([{fk}(dk), "=>", {fv}(dv)], ""))), ","), "}}"], "")'
        )
    elif k == "set_from_iter":
        body.append(f"\t{cv}_s : Set({ety_s})")
        if ci % 2 == 0:
            body.append(f"\t{cv}_s = Set.from_iter({it_v})")
        else:
            body.append(f"\t{cv}_s = Iter.collect({it_v})")
        body.append(
            f'\t{cv} = Str.join_with(["sfi({it_v})={{", Str.join_with(sort_strs(List.map(Set.to_list({cv}_s), {ff})), ","), "}}"], "")'
        )
    elif k == "u8_from_utf8_lossy":
        body.append(
            f'\t{cv} = Str.concat("u8s({it_v})=", esc_str(Str.from_utf8_lossy(List.from_iter({it_v}))))'
        )
    elif k == "iter_fold_str":
        body.append(
            f'\t{cv} = Str.concat("fld({it_v})=", esc_str(Iter.fold({it_v}, cap_pre, '
            f'|acc, item| Str.join_with([acc, "|", {ff}(item)], ""))))'
        )
    elif k == "iter_first":
        body.append(
            f'\t{cv} = match Iter.first({it_v}) {{ Ok(x) => Str.join_with(["fst({it_v})=Ok(", {ff}(x), ")"], ""), '
            f'Err(IterWasEmpty) => "fst({it_v})=Empty" }}'
        )
    elif k == "iter_next_peek":
        body.append(f"\t{cv} = {{")
        body.append(f"\t\tvar $cur = {it_v}")
        body.append(f'\t\tvar $res = "nxt({it_v})=Done|[]"')
        body.append("\t\twhile Bool.True {")
        body.append("\t\t\tmatch Iter.next($cur) {")
        body.append("\t\t\t\tDone => { break }")
        body.append("\t\t\t\tSkip({ rest }) => { $cur = rest }")
        body.append("\t\t\t\tOne({ item, rest }) => {")
        body.append(
            f'\t\t\t\t\t$res = Str.join_with(["nxt({it_v})=One(", {ff}(item), ")|[", '
            f'Str.join_with(List.map(List.from_iter(rest), {ff}), ","), "]"], "")'
        )
        body.append("\t\t\t\t\tbreak")
        body.append("\t\t\t\t}")
        body.append("\t\t\t}")
        body.append("\t\t}")
        body.append("\t\t$res")
        body.append("\t}")
    elif k == "iter_sum":
        body.append(f'\t{cv} = Str.concat("sum({it_v})=", Iter.sum({it_v}).to_str())')
    elif k == "iter_product":
        body.append(
            f'\t{cv} = match Iter.product(Iter.map({it_v}, |n| (n % 5.U64) + 1.U64)) {{ '
            f'Ok(p) => Str.join_with(["prd({it_v})=Ok(", p.to_str(), ")"], ""), '
            f'Err(IterWasEmpty) => "prd({it_v})=Empty" }}'
        )
    elif k == "iter_min":
        body.append(
            f'\t{cv} = match Iter.min({it_v}) {{ Ok(m) => Str.join_with(["min({it_v})=Ok(", m.to_str(), ")"], ""), '
            f'Err(IterWasEmpty) => "min({it_v})=Empty" }}'
        )
    elif k == "iter_max":
        body.append(
            f'\t{cv} = match Iter.max({it_v}) {{ Ok(m) => Str.join_with(["max({it_v})=Ok(", m.to_str(), ")"], ""), '
            f'Err(IterWasEmpty) => "max({it_v})=Empty" }}'
        )
    elif k == "for_find_first":
        pk = cons.args[0]
        body.append(f"\t{cv} = {{")
        body.append(f'\t\tvar $ans = "fnd({it_v})=NF"')
        body.append(f"\t\tfor item in {it_v} {{")
        body.append(f"\t\t\tif {_emit_pred_expr(pk, 'item')} {{")
        body.append(f'\t\t\t\t$ans = Str.join_with(["fnd({it_v})=Ok(", {ff}(item), ")"], "")')
        body.append("\t\t\t\tbreak")
        body.append("\t\t\t}")
        body.append("\t\t}")
        body.append("\t\t$ans")
        body.append("\t}")
    elif k == "for_fold_until":
        lim = cons.args[0]
        body.append(f"\t{cv} = {{")
        body.append(f"\t\tinit_acc : List({ety_s})")
        body.append("\t\tinit_acc = []")
        body.append("\t\tvar $acc = init_acc")
        body.append(f"\t\tfor item in {it_v} {{")
        body.append(f"\t\t\tif List.len($acc) >= {lim}.U64 + z {{")
        body.append("\t\t\t\tbreak")
        body.append("\t\t\t}")
        body.append("\t\t\t$acc = List.append($acc, item)")
        body.append("\t\t}")
        body.append(f'\t\tStr.join_with(["fdu({it_v})=[", Str.join_with(List.map($acc, {ff}), ","), "]"], "")')
        body.append("\t}")
    elif k == "for_any":
        pk = cons.args[0]
        body.append(f"\t{cv} = {{")
        body.append("\t\tvar $hit = Bool.False")
        body.append(f"\t\tfor item in {it_v} {{")
        body.append(f"\t\t\tif {_emit_pred_expr(pk, 'item')} {{")
        body.append("\t\t\t\t$hit = Bool.True")
        body.append("\t\t\t\tbreak")
        body.append("\t\t\t}")
        body.append("\t\t}")
        body.append(f'\t\tStr.concat("any({it_v})=", fmt_bool($hit))')
        body.append("\t}")
    elif k == "for_all":
        pk = cons.args[0]
        body.append(f"\t{cv} = {{")
        body.append("\t\tvar $ok = Bool.True")
        body.append(f"\t\tfor item in {it_v} {{")
        body.append(f"\t\t\tif !({_emit_pred_expr(pk, 'item')}) {{")
        body.append("\t\t\t\t$ok = Bool.False")
        body.append("\t\t\t\tbreak")
        body.append("\t\t\t}")
        body.append("\t\t}")
        body.append(f'\t\tStr.concat("all({it_v})=", fmt_bool($ok))')
        body.append("\t}")
    elif k == "for_count":
        body.append(f"\t{cv} = {{")
        body.append("\t\tvar $n = 0.U64")
        body.append(f"\t\tfor _item in {it_v} {{")
        body.append("\t\t\t$n = $n + 1.U64")
        body.append("\t\t}")
        body.append(f'\t\tStr.concat("cnt({it_v})=", $n.to_str())')
        body.append("\t}")
    else:
        raise ValueError(f"unknown IterConsumer kind: {k}")
    return cv


def emit_app(prog: Prog) -> str:
    lines: list[str] = [PREAMBLE]

    for ss in prog.static_strs:
        lines += [f"{ss.name} : Str", f"{ss.name} = {roc_string(ss.value)}", ""]

    for i, c in enumerate(prog.str_cases):
        body: list[str] = []
        note_vars: list[str] = []
        for st in c.steps:
            _emit_str_step(st, body, note_vars)

        parts: list[str] = [f'"s{i}"']
        if note_vars:
            parts.append(f'Str.concat("notes=", Str.join_with([{", ".join(note_vars)}], ","))')
        else:
            parts.append('"notes=-"')

        observed = list(c.watch_vars) + [s for s in c.static_refs if s not in c.watch_vars]
        for w in observed:
            ov = f"obs_{w}"
            body.append(
                f'\t{ov} = Str.join_with(["{w}=len:", Str.count_utf8_bytes({w}).to_str(), '
                f'"/emp:", fmt_bool(Str.is_empty({w})), "/inv:", fmt_bool(check_str_inv({w})), '
                f'"/val:", esc_str({w})], "")'
            )
            parts.append(ov)

        for pi, (pop, vn, probe) in enumerate(c.pred_probes):
            pv = f"pr_{pi}"
            if pop == "starts_with":
                expr = f"Str.starts_with({vn}, {roc_runtime_str(probe)})"
                tag = "sw"
            elif pop == "ends_with":
                expr = f"Str.ends_with({vn}, {roc_runtime_str(probe)})"
                tag = "ew"
            elif pop == "contains":
                expr = f"Str.contains({vn}, {roc_runtime_str(probe)})"
                tag = "ct"
            elif pop == "caseless_eq":
                expr = f"Str.caseless_ascii_equals({vn}, {roc_runtime_str(probe)})"
                tag = "ce"
            else:
                raise ValueError(f"unknown pred_probe: {pop}")
            body.append(f'\t{pv} = Str.concat("{tag}({vn})=", fmt_bool({expr}))')
            parts.append(pv)

        for ei, (w1, w2) in enumerate(c.eq_pairs):
            ev = f"eq_{ei}"
            body.append(f'\t{ev} = Str.concat("eq({w1},{w2})=", fmt_bool(Str.is_eq({w1}, {w2})))')
            parts.append(ev)

        body.append(f'\tStr.join_with([{", ".join(parts)}], " ")')
        uses_z = any(" z)" in ln or "(z)" in ln or " z " in ln or "+ z" in ln or "if z ==" in ln for ln in body)
        param = "z" if uses_z else "_z"
        lines += [f"str_case_{i} : U64 -> Str", f"str_case_{i} = |{param}| {{"] + body + ["}", ""]

    for i, c in enumerate(prog.iter_cases):
        body = []
        body.append(f"\tcap_str = {roc_runtime_str(c.cap_str)}")
        body.append(f"\tcap_list : List(U64)")
        body.append(f"\tcap_list = {roc_runtime_val('ListU64', c.cap_list)}")
        body.append(f"\tcap_pre = {roc_runtime_str(c.cap_prefix)}")

        for src in c.sources:
            _emit_iter_source(src, body)

        ty_map: dict[str, str] = {}
        for st in c.steps:
            _emit_iter_step(st, body)
            ty_map[st.out_var] = st.elem_ty

        parts = [f'"i{i}"']
        for ci, cons in enumerate(c.consumers):
            parts.append(_emit_iter_consumer(ci, cons, ty_map, body))

        body.append('\tcap_obs = Str.join_with(["cap=", esc_str(cap_str), "|", fmt_list_u64(cap_list)], "")')
        parts.append("cap_obs")

        for si, src in enumerate(c.sources):
            sv = f"sobs_{si}"
            if src.kind == "list":
                ff = _fmt_fn_name(src.elem_ty)
                body.append(
                    f'\t{sv} = Str.join_with(["{src.name}=[", Str.join_with(List.map({src.name}, {ff}), ","), "]"], "")'
                )
            elif src.kind == "str":
                body.append(f'\t{sv} = Str.concat("{src.name}=", esc_str({src.name}))')
            elif src.kind == "dict":
                body.append(
                    f'\t{sv} = Str.join_with(["{src.name}={{", Str.join_with('
                    f'sort_strs(List.map(Dict.to_list({src.name}), |(dk, dv)| Str.join_with([dk.to_str(), "=>", esc_str(dv)], ""))), ","), "}}"], "")'
                )
            elif src.kind == "set":
                ff = _fmt_fn_name(src.elem_ty)
                body.append(
                    f'\t{sv} = Str.join_with(["{src.name}={{", Str.join_with(sort_strs(List.map(Set.to_list({src.name}), {ff})), ","), "}}"], "")'
                )
            parts.append(sv)

        body.append(f'\tStr.join_with([{", ".join(parts)}], " ")')
        uses_z = any(" z)" in ln or "(z)" in ln or " z " in ln or "+ z" in ln or "if z ==" in ln for ln in body)
        param = "z" if uses_z else "_z"
        lines += [f"iter_case_{i} : U64 -> Str", f"iter_case_{i} = |{param}| {{"] + body + ["}", ""]

    calls = [f"str_case_{i}(z)" for i in range(len(prog.str_cases))] + [
        f"iter_case_{i}(z)" for i in range(len(prog.iter_cases))
    ]
    lines += [
        "main! = |args| {",
        "\tz : U64",
        "\tz = args.len() * 0.U64",
        f'\techo!(Str.join_with([{", ".join(calls)}], "\\n"))',
        "\tOk({})",
        "}",
    ]
    return "\n".join(lines) + "\n"
