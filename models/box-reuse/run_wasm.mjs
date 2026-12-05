// Node.js runner for box-reuse wasm32 verification.
// Instantiates a compiled .wasm module, resets allocation counters, runs
// wasm_main(), reads the returned UTF-8 Str bytes from linear memory, frees
// the returned Str via wasm_free_result(), reads alloc/dealloc counts, and
// prints a single structured JSON object to stdout.
//
// Usage: node run_wasm.mjs <path/to/module.wasm>

import fs from "node:fs";

const wasmPath = process.argv[2];
if (!wasmPath) {
  process.stderr.write("usage: node run_wasm.mjs <module.wasm>\n");
  process.exit(2);
}

let instance = null;
const dbgMessages = [];
const expectFailures = [];
let panicMessage = null;

function readUtf8(ptr, len) {
  if (!instance || !instance.exports.memory) return "<no memory>";
  const uptr = ptr >>> 0;
  const ulen = len >>> 0;
  const buf = instance.exports.memory.buffer;
  if (uptr + ulen > buf.byteLength) {
    return `<OOB ptr=${uptr} len=${ulen} mem=${buf.byteLength}>`;
  }
  return Buffer.from(buf, uptr, ulen).toString("utf8");
}

class RocPanicError extends Error {
  constructor(msg) {
    super(msg);
    this.name = "RocPanicError";
  }
}

try {
  const bytes = fs.readFileSync(wasmPath);
  const mod = new WebAssembly.Module(bytes);
  const env = {};
  for (const imp of WebAssembly.Module.imports(mod)) {
    if (imp.kind !== "function") continue;
    if (imp.name === "roc_panic" || imp.name === "roc_crashed") {
      env[imp.name] = (ptr, len) => {
        panicMessage = readUtf8(ptr, len);
        throw new RocPanicError(panicMessage);
      };
    } else if (imp.name === "roc_dbg") {
      env[imp.name] = (ptr, len) => {
        dbgMessages.push(readUtf8(ptr, len));
      };
    } else if (imp.name === "roc_expect_failed") {
      env[imp.name] = (ptr, len) => {
        expectFailures.push(readUtf8(ptr, len));
      };
    } else {
      env[imp.name] = () => 0;
    }
  }

  instance = new WebAssembly.Instance(mod, { env });
  const ex = instance.exports;

  if (typeof ex.wasm_reset_alloc_counts === "function") {
    ex.wasm_reset_alloc_counts();
  }

  const ptr = ex.wasm_main() >>> 0;
  const len = ex.wasm_result_len() >>> 0;
  const result = readUtf8(ptr, len);

  if (typeof ex.wasm_free_result === "function") {
    ex.wasm_free_result();
  }

  const allocs =
    typeof ex.wasm_alloc_count === "function" ? ex.wasm_alloc_count() >>> 0 : -1;
  const deallocs =
    typeof ex.wasm_dealloc_count === "function" ? ex.wasm_dealloc_count() >>> 0 : -1;

  process.stdout.write(
    JSON.stringify({
      ok: true,
      result,
      allocs,
      deallocs,
      dbg: dbgMessages,
      expect_failed: expectFailures,
    }) + "\n"
  );
} catch (err) {
  const isPanic = err instanceof RocPanicError;
  process.stdout.write(
    JSON.stringify({
      ok: false,
      kind: isPanic ? "roc_panic" : "wasm_trap",
      error: isPanic ? panicMessage : String(err && err.message ? err.message : err),
      dbg: dbgMessages,
      expect_failed: expectFailures,
    }) + "\n"
  );
  process.exit(1);
}
