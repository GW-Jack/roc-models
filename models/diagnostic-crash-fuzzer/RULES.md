# Rules

This model checks compiler crash-freedom on malformed, partially-annotated, and edge-case ill-typed Roc programs.

## The contract

Per `design.md` ("Every Rejection Is Explicit Recovery" and "Compiler Invariants"):

- Every compiler stage after parsing/error-reporting consumes explicit recovery data produced by earlier stages.
- User-facing failures (syntax errors, name resolution errors, opaque-access errors, cyclic aliases, missing methods,
  unsatisfied `where` constraints, type mismatches, non-encodable codec types, `?` outside `Try`) are never compiler
  invariants: they must be reported cleanly as diagnostics, never trigger a panic, assertion failure, unreachable,
  signal, or hang.
- `roc check`, `roc test`, and `roc build` (both `--opt=dev` / Boxy and `--opt=speed` / Monotype specialization) all
  consume the checked module artifact, so rejected constructs in live definitions, dead helper functions, `expect`
  blocks, and imported modules must lower or bail cleanly without tripping post-check invariants.

## D1. Clean termination without crash across every compiler mode

For every generated or fixture program (whether well-typed or ill-typed, 1-module or 2-module), every compiler
invocation in the command matrix:

1. `check`: `roc check --no-cache <entry>`
2. `test`: `roc test --no-cache <entry>`
3. `build-dev`: `roc build --no-cache --opt=dev --specialize=no <entry>`
4. `build-speed`: `roc build --no-cache --opt=speed --specialize=yes <entry>`

(and optionally `build-speed-boxy`: `roc build --no-cache --opt=speed --specialize=no`, `build-dev-spec`, `test-speed`
via `--commands`) MUST satisfy:

- **Exit code**: terminates with exit code `0` (clean), `1` (error diagnostic or test failure), or `2` (warnings).
- **No panic / ICE**: combined stdout+stderr MUST NOT contain `panic:`, `invariant violated`, `reached unreachable`,
  `internal compiler error`, `Segmentation fault`, `Illegal instruction`, `Bus error`, `Abort trap`,
  `stack overflow in the Roc compiler`, or `assertion failed`.
- **No signal**: exit code MUST NOT be negative (`< 0`) or signal-encoded (`>= 128`, e.g. SIGSEGV=11 / 139, SIGABRT=6 / 134).
- **No hang**: terminates within the configured per-command timeout (default 90s).

### Classification labels

- `clean`: exit code `0`, no panic/signal, no reported errors (D1 satisfied).
- `diag`: exit code `0`, `1`, or `2`, no panic/signal, clean error/warning diagnostics (D1 satisfied).
- `panic`: output matches a compiler panic/invariant/unreachable/ICE pattern (D1 VIOLATED).
- `signal(N)`: process died from POSIX signal `N` (D1 VIOLATED).
- `timeout`: process exceeded the timeout (D1 VIOLATED).
- `bad-exit(N)`: process exited with an unexpected non-diagnostic code `N` outside `{0, 1, 2}` (D1 VIOLATED).

### Not a failure

- Valid programs passing all commands (`clean`).
- Ill-typed programs reporting any number of diagnostics (`diag`) — including differing diagnostic counts across
  `check`, `test`, and `build` (for example, `roc build --opt=speed` emitting a `dbg` warning with exit code `2`, or
  `roc test` failing an `expect`).
