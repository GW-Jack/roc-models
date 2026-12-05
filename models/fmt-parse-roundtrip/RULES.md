# Rules

Each rule is a formal invariant of Roc's formatter (`roc fmt`) and parser (`src/parse/`) checked on every generated
program and on every `.roc` file passed to `./run.sh check`. Paths below are relative to the `roc` repository root.

Let `p` be the byte contents of a Roc source file, `fmt_file(p)` be the file contents after running `roc fmt` on a
temporary copy of `p`, and `fmt_stdin(p)` be stdout of `roc fmt --stdin` given `p`.

## F1: No crash, no truncation, and file/stdin agreement

1. **No crash or hang**: `roc fmt <file>`, `roc fmt --stdin`, `roc fmt --check <file>`, and `roc check <file>` never
   panic, trigger a compiler invariant, terminate with a signal, or time out—whether `p` is valid or malformed.
2. **No truncation on success**: If `p` is non-empty (contains non-whitespace bytes) and `roc fmt` exits 0, then
   `fmt_file(p)` and `fmt_stdin(p)` are non-empty.
3. **No corruption on failure**: If `roc fmt <file>` exits non-zero (for example, on a parse error), the bytes of the
   target file on disk remain byte-for-byte identical to `p` (never truncated or partially overwritten).
4. **File/stdin equivalence**: Whenever `roc fmt <file>` and `roc fmt --stdin` both exit 0 on `p`,
   `fmt_file(p) == fmt_stdin(p)` byte-for-byte.

Where it is enforced:

- `src/fmt/fmt.zig`: `tokenizationPermitsFormatting`, `parseDiagnosticsPermitFormatting`, `formatFilePath`,
  `formatStdin`, `formatAst`.
- `src/cli/main.zig`: `roc fmt` CLI dispatch, file read/write, and `--stdin` handling.
- Historical motivation: `#13541` (file truncation / data loss), `#13366`, `#13677` (parser/checker segfault).

## F2: Parse and check preservation

1. **Valid programs format cleanly**: If `roc check` reports 0 errors on `p` (exit code 0 or 2 with warnings only), then
   `roc fmt` MUST exit 0 on `p` (both file mode and `--stdin`).
2. **No new check errors**: If `roc check` reports 0 errors on `p`, then `roc check` on `fmt(p)` MUST also report 0
   errors (and never panic or crash).
3. **Second-parse preservation**: Whenever `roc fmt` exits 0 on `p` (even if `p` has type errors or comes from
   `--mut-syntax`), a second pass of `roc fmt` on `fmt(p)` MUST also parse and exit 0 without parse errors.

Where it is enforced:

- `src/fmt/fmt.zig`: AST-to-source emission (`formatAst`) and `FormatTestError.SecondParseFailed`.
- `src/fmt/open_rows.zig`: conservative elimination of redundant `..` open tag-union extensions in output positions so
  formatted annotations preserve checker meaning.
- `src/parse/tokenize.zig`, `src/parse/Parser.zig`, `src/parse/AST.zig`.

## F3: Idempotence and `--check` agreement

1. **Byte-for-byte idempotence**: Whenever `roc fmt` exits 0 on `p`, letting `p1 = fmt(p)`, formatting a second time
   MUST satisfy `fmt_file(p1) == p1` and `fmt_stdin(p1) == p1` byte-for-byte.
2. **`--check` accepts formatted output**: `roc fmt --check` on a temporary file containing `p1` MUST exit 0.
3. **`--check` matches diff**: On the original input `p` (when `roc fmt` succeeds):
   - If `p1 == p`, `roc fmt --check` on `p` MUST exit 0.
   - If `p1 != p`, `roc fmt --check` on `p` MUST exit non-zero (1).

Where it is enforced:

- `src/fmt/fmt.zig`: `FormatTestError.FormattingNotStable`, `FormattingResult.unformatted_files`, and `--check`
  comparison logic.
- Historical motivation: `#13475` (`roc fmt --check` disagreement).

## F4: Semantic preservation

For every program `p` that passes `roc check` with 0 errors and defines `main!` and/or top-level `expect`s:

1. **App execution**: Running `p` and `fmt(p)` via `roc run --no-color --no-cache --opt=interpreter` MUST produce the
   exact same exit code, exact same stdout bytes, and exact same stderr behavior (no crash).
2. **Test execution**: When `p` contains top-level `expect`s, running `roc test --no-color --no-cache --opt=dev` on `p`
   and `fmt(p)` MUST agree on pass/fail status (exit code and pass/fail outcome).

This catches silent semantic mangling by `roc fmt`—such as broken operator precedence or associativity, dropped
parentheses, mangled string interpolations `"${...}"`, altered string escapes (`\n`, `\t`, `\"`, `\\`, `\$`,
`\u(...)`), multiline string `\\` whitespace corruption, or rewritten `if`/`else`/`match` bindings.

Where it is enforced:

- `src/fmt/fmt.zig`: expression parenthesization (`if` conditions, binary operator precedence, pipe chains, unary
  operators, string/multiline-string/interpolation formatting, numeric literals).
- `docs/langref/operators.md` (precedence table), `docs/langref/if-else.md` (braceless `if` parenthesization),
  `docs/langref/strings.md` (escapes, interpolation, multiline strings).

## F5: Comment and whitespace resilience

1. **Comment preservation**: Every generated `# ...` line comment carries a unique marker token (`c<N>`). After
   `roc fmt`, every marker MUST still appear in a `#` comment in `fmt(p)`, in the exact same order and with the same
   count—no comment may be silently dropped, reordered, duplicated, or turned into code.
2. **Construct and layout coverage**: The compositional generator stresses `#` comments in valid grammar boundaries
   (top-level, between annotation and definition, before `where`, inside `{ ... }` blocks, between `|>` pipe stages,
   between `match` arms, inside `if`/`else if`/`else`, inside record/list/tuple literals, inside nominal `.{ ... }`
   blocks, and trailing on lines) alongside varied indentation, spacing, blank lines, CRLF (`\r\n`), multiline strings
   `\\`, interpolations `"${...}"`, unicode escapes `\u(...)`, hex/binary/octal/underscore/suffixed numeric literals
   (`.I64`, `.U64`, `.Dec`), lambdas, `match` guards and `|` alternatives, `while`/`for`/`var $x`, `??`/`?`, nominal
   types (`:=` and `::`) with methods, open tag union annotations, and chained operators (`+`, `-`, `*`, `//`, `%`,
   `==`, `!=`, `<`, `<=`, `and`, `or`, `|>`).

Where it is enforced:

- `src/fmt/fmt.zig`: comment flushing (`flushCommentsBefore`, trailing/leading comments) and
  `FormatTestError.CommentsNotPreserved`.
- `src/parse/tokenize.zig`: line comment lexing and CRLF handling.
