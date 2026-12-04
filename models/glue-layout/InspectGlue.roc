## Machine-readable S-expression dumper for the `roc glue` TypeTable.
## Consumes the compiler-emitted `GlueInput` (via the embedded `glue` platform)
## and writes `glue_dump.sexp` containing every `TypeInfo` (repr, dual-width
## AbiLayout, HostRcPlan, shape_id), every provided export, and every hosted
## function signature.
app [make_glue] { pf: platform glue }

import pf.AbiFieldLayout
import pf.AbiLayout
import pf.AbiLayoutDetails
import pf.AbiTagLayout
import pf.CallableSignature
import pf.File
import pf.GlueInput
import pf.HostRcPlan
import pf.HostedFunctionInfo
import pf.ProvidedExport
import pf.ProvidesEntry
import pf.RecordField
import pf.TagVariant
import pf.TypeInfo
import pf.TypeRepr
import pf.Types

make_glue : List(Types) -> Try(List(File), Str)
make_glue = |types_list| {
	input = GlueInput.from_types(types_list)
	content = render_glue_input(input)
	Ok([{ name: "glue_dump.sexp", content }])
}

quote_str : Str -> Str
quote_str = |s| {
	var $out = "\""
	for b in Str.to_utf8(s) {
		if b == 34 {
			$out = Str.concat($out, "\\\"")
		} else if b == 92 {
			$out = Str.concat($out, "\\\\")
		} else if b == 10 {
			$out = Str.concat($out, "\\n")
		} else if b == 13 {
			$out = Str.concat($out, "\\r")
		} else if b == 9 {
			$out = Str.concat($out, "\\t")
		} else {
			match Str.from_utf8([b]) {
				Ok(ch) => {
					$out = Str.concat($out, ch)
				}
				Err(_) => {
					$out = Str.concat($out, "?")
				}
			}
		}
	}
	Str.concat($out, "\"")
}

bool_str : Bool -> Str
bool_str = |b| if b "true" else "false"

join_u64s : List(U64) -> Str
join_u64s = |items| {
	var $out = "("
	var $first = Bool.True
	for x in items {
		if !$first {
			$out = Str.concat($out, " ")
		}
		$first = Bool.False
		$out = Str.concat($out, U64.to_str(x))
	}
	Str.concat($out, ")")
}

render_rc : HostRcPlan -> Str
render_rc = |rc|
	match rc {
		RcNoop => "noop"
		RcRefcounted => "refcounted"
		RcRocReleased => "roc_released"
	}

render_record_field : RecordField -> Str
render_record_field = |f|
	"(field (name ${quote_str(f.name)}) (type_id ${U64.to_str(f.type_id)}) (is_padding ${bool_str(f.is_padding)}))"

render_tag_variant : TagVariant -> Str
render_tag_variant = |t|
	"(tag (name ${quote_str(t.name)}) (payload ${join_u64s(t.payload)}))"

render_callable_sig : CallableSignature -> Str
render_callable_sig = |sig|
	match sig {
		Known(fs) => "(known (args ${join_u64s(fs.args)}) (ret ${U64.to_str(fs.ret)}))"
		Opaque => "(opaque)"
	}

render_repr : TypeRepr -> Str
render_repr = |repr|
	match repr {
		RocBool => "(bool)"
		RocBox(inner) => "(box ${U64.to_str(inner)})"
		RocDec => "(dec)"
		RocErasedCallable(sig) => "(erased_callable ${render_callable_sig(sig)})"
		RocF32 => "(f32)"
		RocF64 => "(f64)"
		RocI128 => "(i128)"
		RocI16 => "(i16)"
		RocI32 => "(i32)"
		RocI64 => "(i64)"
		RocI8 => "(i8)"
		RocList(elem) => "(list ${U64.to_str(elem)})"
		RocRecord(rec) => {
			var $fields = ""
			for f in rec.fields {
				$fields = Str.concat($fields, " ${render_record_field(f)}")
			}
			"(record (name ${quote_str(rec.name)}) (anonymous ${bool_str(rec.anonymous)}) (fields (${$fields})))"
		}
		RocStr => "(str)"
		RocTagUnion(tu) => {
			var $tags = ""
			for t in tu.tags {
				$tags = Str.concat($tags, " ${render_tag_variant(t)}")
			}
			"(tag_union (name ${quote_str(tu.name)}) (tags (${$tags})))"
		}
		RocU128 => "(u128)"
		RocU16 => "(u16)"
		RocU32 => "(u32)"
		RocU64 => "(u64)"
		RocU8 => "(u8)"
		RocU8x16 => "(u8x16)"
		RocI8x16 => "(i8x16)"
		RocU16x8 => "(u16x8)"
		RocI16x8 => "(i16x8)"
		RocU32x4 => "(u32x4)"
		RocI32x4 => "(i32x4)"
		RocU64x2 => "(u64x2)"
		RocI64x2 => "(i64x2)"
		RocUnit => "(unit)"
		RocUnknown(name) => "(unknown ${quote_str(name)})"
	}

render_abi_field : AbiFieldLayout -> Str
render_abi_field = |f|
	"(abi_field (name ${quote_str(f.name)}) (original_index ${U64.to_str(f.original_index)}) (type_id ${U64.to_str(f.type_id)}) (is_padding ${bool_str(f.is_padding)}) (offset32 ${U64.to_str(f.offset32)}) (size32 ${U64.to_str(f.size32)}) (align32 ${U64.to_str(f.alignment32)}) (offset64 ${U64.to_str(f.offset64)}) (size64 ${U64.to_str(f.size64)}) (align64 ${U64.to_str(f.alignment64)}))"

render_abi_tag : AbiTagLayout -> Str
render_abi_tag = |t| {
	var $pfields = ""
	for f in t.payload_fields {
		$pfields = Str.concat($pfields, " ${render_abi_field(f)}")
	}
	"(abi_tag (name ${quote_str(t.name)}) (discriminant ${U64.to_str(t.discriminant)}) (payload ${join_u64s(t.payload)}) (payload_size32 ${U64.to_str(t.payload_size32)}) (payload_align32 ${U64.to_str(t.payload_alignment32)}) (payload_size64 ${U64.to_str(t.payload_size64)}) (payload_align64 ${U64.to_str(t.payload_alignment64)}) (payload_fields (${$pfields})))"
}

render_abi_details : AbiLayoutDetails -> Str
render_abi_details = |details|
	match details {
		AbiBuiltin => "(builtin)"
		AbiRecord(rec) => {
			var $fields = ""
			for f in rec.fields {
				$fields = Str.concat($fields, " ${render_abi_field(f)}")
			}
			"(record (${$fields}))"
		}
		AbiTagUnion(tu) => {
			var $tags = ""
			for t in tu.tags {
				$tags = Str.concat($tags, " ${render_abi_tag(t)}")
			}
			"(tag_union (discriminant_size ${U64.to_str(tu.discriminant_size)}) (discriminant_offset32 ${U64.to_str(tu.discriminant_offset32)}) (discriminant_offset64 ${U64.to_str(tu.discriminant_offset64)}) (has_payload ${bool_str(tu.has_payload)}) (tags (${$tags})))"
		}
	}

render_abi_layout : AbiLayout -> Str
render_abi_layout = |l|
	"(layout (size32 ${U64.to_str(l.size32)}) (align32 ${U64.to_str(l.alignment32)}) (size64 ${U64.to_str(l.size64)}) (align64 ${U64.to_str(l.alignment64)}) (contains_refcounted ${bool_str(l.contains_refcounted)}) (details ${render_abi_details(l.details)}))"

render_type_info : U64, TypeInfo -> Str
render_type_info = |id, info|
	"  (type (id ${U64.to_str(id)}) (shape_id ${U64.to_str(info.shape_id)}) (rc ${render_rc(info.rc)}) (repr ${render_repr(info.repr)}) ${render_abi_layout(info.layout)})\n"

render_provides_entry : ProvidesEntry -> Str
render_provides_entry = |entry| {
	exported_str =
		match entry.exported {
			ProvidedData(tid) => "(data ${U64.to_str(tid)})"
			ProvidedProcedure(sig) => "(procedure (args ${join_u64s(sig.args)}) (ret ${U64.to_str(sig.ret)}))"
		}
	"  (provides (name ${quote_str(entry.name)}) (ffi_symbol ${quote_str(entry.ffi_symbol)}) (exported ${exported_str}))\n"
}

render_hosted_fn : HostedFunctionInfo -> Str
render_hosted_fn = |func|
	"  (hosted (index ${U64.to_str(func.index)}) (name ${quote_str(func.name)}) (ffi_symbol ${quote_str(func.ffi_symbol)}) (args ${join_u64s(func.arg_type_ids)}) (ret ${U64.to_str(func.ret_type_id)}) (type_str ${quote_str(func.type_str)}))\n"

render_glue_input : GlueInput -> Str
render_glue_input = |input| {
	var $out = "(glue-dump 1\n (provides\n"
	for entry in input.provides_entries {
		$out = Str.concat($out, render_provides_entry(entry))
	}
	$out = Str.concat($out, " )\n (hosted\n")
	for func in input.hosted_functions {
		$out = Str.concat($out, render_hosted_fn(func))
	}
	$out = Str.concat($out, " )\n (types\n")
	var $id = 0
	for info in input.types {
		$out = Str.concat($out, render_type_info($id, info))
		$id = $id + 1
	}
	Str.concat($out, " )\n)\n")
}
