//! Minimal, self-contained wasm32 freestanding host for wasm-dev-diff.
//!
//! Compiled on demand with `zig build-obj -target wasm32-freestanding` into
//! `<OUT>/host_cache/host.wasm` and linked with compiled Roc apps via
//! `platform/main.roc`.
//!
//! Exports:
//! - Symbol-ABI runtime callbacks: roc_alloc, roc_dealloc, roc_realloc,
//!   roc_dbg, roc_expect_failed, roc_crashed
//! - Hosted callback: roc_runtime_seed
//! - JS runner entrypoints: wasm_main, wasm_result_len, wasm_free_result,
//!   wasm_reset_alloc_counts, wasm_alloc_count, wasm_dealloc_count

const std = @import("std");

// Imported host callbacks from JS ("env" namespace).
const env = struct {
    extern "env" fn roc_panic(ptr: [*]const u8, len: usize) noreturn;
    extern "env" fn roc_dbg(ptr: [*]const u8, len: usize) void;
    extern "env" fn roc_expect_failed(ptr: [*]const u8, len: usize) void;
};

pub const panic = std.debug.FullPanic(panicImpl);

fn panicImpl(msg: []const u8, _: ?usize) noreturn {
    env.roc_panic(msg.ptr, msg.len);
}

const wasm_allocator = std.heap.wasm_allocator;

// Size-prefix allocator scheme matching Roc's host_alloc/tracking.zig:
// `roc_dealloc` does not receive the allocation length (seamless slices make it
// unknown at runtime), so we prefix every allocation with its total size.
fn sizeStorageBytes(alignment: usize) usize {
    return @max(alignment, @alignOf(usize));
}

fn backingAlignment(alignment: usize) std.mem.Alignment {
    return std.mem.Alignment.fromByteUnits(@max(alignment, @alignOf(usize)));
}

fn storedTotalSize(ptr: *const anyopaque) usize {
    const size_ptr: *const usize = @ptrFromInt(@intFromPtr(ptr) - @sizeOf(usize));
    return size_ptr.*;
}

fn basePtr(ptr: *anyopaque, alignment: usize) [*]u8 {
    return @ptrFromInt(@intFromPtr(ptr) - sizeStorageBytes(alignment));
}

fn trackedAlloc(length: usize, alignment: usize) ?*anyopaque {
    const prefix = sizeStorageBytes(alignment);
    const total = length + prefix;
    const base = wasm_allocator.rawAlloc(total, backingAlignment(alignment), @returnAddress()) orelse return null;
    const size_ptr: *usize = @ptrFromInt(@intFromPtr(base) + prefix - @sizeOf(usize));
    size_ptr.* = total;
    return @ptrFromInt(@intFromPtr(base) + prefix);
}

fn trackedDealloc(ptr: *anyopaque, alignment: usize) void {
    const total = storedTotalSize(ptr);
    const base = basePtr(ptr, alignment);
    wasm_allocator.rawFree(base[0..total], backingAlignment(alignment), @returnAddress());
}

fn trackedRealloc(ptr: *anyopaque, new_length: usize, alignment: usize) ?*anyopaque {
    const prefix = sizeStorageBytes(alignment);
    const old_total = storedTotalSize(ptr);
    const old_base = basePtr(ptr, alignment);
    const new_total = new_length + prefix;
    const new_base = wasm_allocator.rawAlloc(new_total, backingAlignment(alignment), @returnAddress()) orelse return null;
    const copy_len = @min(old_total, new_total);
    @memcpy(new_base[0..copy_len], old_base[0..copy_len]);
    const new_size_ptr: *usize = @ptrFromInt(@intFromPtr(new_base) + prefix - @sizeOf(usize));
    new_size_ptr.* = new_total;
    wasm_allocator.rawFree(old_base[0..old_total], backingAlignment(alignment), @returnAddress());
    return @ptrFromInt(@intFromPtr(new_base) + prefix);
}

var alloc_counts: [2]usize = .{ 0, 0 };

export fn roc_alloc(length: usize, alignment: usize) callconv(.c) *anyopaque {
    alloc_counts[0] += 1;
    return trackedAlloc(length, alignment) orelse @trap();
}

export fn roc_dealloc(ptr: *anyopaque, alignment: usize) callconv(.c) void {
    alloc_counts[1] += 1;
    trackedDealloc(ptr, alignment);
}

export fn roc_realloc(ptr: *anyopaque, new_length: usize, alignment: usize) callconv(.c) *anyopaque {
    alloc_counts[0] += 1;
    alloc_counts[1] += 1;
    return trackedRealloc(ptr, new_length, alignment) orelse @trap();
}

export fn roc_dbg(bytes: [*]const u8, len: usize) callconv(.c) void {
    env.roc_dbg(bytes, len);
}

export fn roc_expect_failed(bytes: [*]const u8, len: usize) callconv(.c) void {
    env.roc_expect_failed(bytes, len);
}

export fn roc_crashed(bytes: [*]const u8, len: usize) callconv(.c) void {
    env.roc_panic(bytes, len);
}

export fn roc_runtime_seed() callconv(.c) u64 {
    return 0;
}

// wasm32 RocStr ABI layout (3 * 4 = 12 bytes, alignment 4):
// - Small string: high bit of `length` (final byte bit 7) is 1; low 7 bits of
//   final byte hold length (0..11); bytes live inline at `&self`.
// - Big string: high bit of `length` is 0; `bytes` points to UTF-8 data;
//   `capacity_or_alloc_ptr` has bit 0 = 1 for seamless slices (allocation data
//   ptr = `capacity_or_alloc_ptr & ~1`) or bit 0 = 0 for regular strings
//   (capacity << 1, allocation data ptr = `bytes`).
const SMALL_STR_BIT: usize = @as(usize, 0x80) << (@bitSizeOf(usize) - 8);
const SEAMLESS_SLICE_TAG: usize = 1;
const REFCOUNT_STATIC_DATA: isize = 0;

const RocStr = extern struct {
    bytes: ?[*]u8,
    capacity_or_alloc_ptr: usize,
    length: usize,

    fn empty() RocStr {
        return .{
            .bytes = null,
            .capacity_or_alloc_ptr = 0,
            .length = SMALL_STR_BIT,
        };
    }

    fn isSmallStr(self: RocStr) bool {
        return @as(isize, @bitCast(self.length)) < 0;
    }

    fn len(self: RocStr) usize {
        if (self.isSmallStr()) {
            const last_byte: u8 = @truncate(self.length >> (@bitSizeOf(usize) - 8));
            return @as(usize, last_byte & 0x7f);
        }
        return self.length;
    }

    fn asU8ptr(self: *const RocStr) [*]const u8 {
        if (self.isSmallStr()) {
            return @ptrCast(self);
        }
        return self.bytes orelse @ptrCast(self);
    }

    fn decref(self: RocStr) void {
        if (self.isSmallStr()) return;
        if (self.capacity_or_alloc_ptr == 0) return;

        const is_slice = (self.capacity_or_alloc_ptr & SEAMLESS_SLICE_TAG) != 0;
        const alloc_addr: usize = if (is_slice)
            (self.capacity_or_alloc_ptr & ~SEAMLESS_SLICE_TAG)
        else
            @intFromPtr(self.bytes);
        if (alloc_addr == 0) return;

        const rc_ptr: [*]isize = @as([*]isize, @ptrFromInt(alloc_addr)) - 1;
        const rc = rc_ptr[0];
        if (rc == REFCOUNT_STATIC_DATA) return;
        if (rc <= 0) {
            const msg = "wasm host: RocStr refcount underflow on wasm_free_result";
            env.roc_panic(msg.ptr, msg.len);
        }
        rc_ptr[0] = rc -% 1;
        if (rc == 1) {
            roc_dealloc(@ptrCast(rc_ptr), @alignOf(usize));
        }
    }
};

extern fn roc_main() callconv(.c) RocStr;

var last_result: RocStr = RocStr.empty();

export fn wasm_main() [*]const u8 {
    last_result = roc_main();
    return last_result.asU8ptr();
}

export fn wasm_result_len() usize {
    return last_result.len();
}

export fn wasm_free_result() void {
    const res = last_result;
    last_result = RocStr.empty();
    res.decref();
}

export fn wasm_reset_alloc_counts() void {
    alloc_counts[0] = 0;
    alloc_counts[1] = 0;
}

export fn wasm_alloc_count() usize {
    return alloc_counts[0];
}

export fn wasm_dealloc_count() usize {
    return alloc_counts[1];
}
