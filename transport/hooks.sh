# White-box compiler observation hooks (shell transport).
#
# Isolates all dev_diagnostics environment variables and invocation shapes so
# models do not hardcode compiler dump flags directly. When roc adopts a unified
# structural observation stream, swap the implementations here.

# Capture final LIR (plus ARC certifier) for a `roc test` invocation.
# Usage: roc_observe_lir_final <work_dir> <file_arg> <log_file> [roc_flags...]
# When ROC_TRANSPORT=structural, also captures `lir.final` via ROC_OBSERVE into
# `${log_file}.obs` (leaving compiler stdout/stderr in `$log_file`).
# Returns the compiler's exit status.
roc_observe_lir_final() {
	local work_dir="$1"
	local file_arg="$2"
	local log_file="$3"
	shift 3
	local rc=0
	if [[ "${ROC_TRANSPORT:-legacy}" == "structural" ]]; then
		local obs_file="${log_file}.obs"
		rm -f "$obs_file"
		(cd "$work_dir" && ROC_VERIFY_ARC=1 ROC_OBSERVE="lir.final@${obs_file}" "$ROC" test --no-cache "$@" "$file_arg") >"$log_file" 2>&1 || rc=$?
	else
		(cd "$work_dir" && ROC_VERIFY_ARC=1 ROC_LIR_DUMP= "$ROC" test --no-cache "$@" "$file_arg") >"$log_file" 2>&1 || rc=$?
	fi
	return "$rc"
}

# Capture per-pass LIR snapshots for a `roc test --opt=speed` invocation.
# Usage: roc_observe_lir_passes <work_dir> <file_arg> <dump_file> <log_file> [roc_flags...]
# When ROC_TRANSPORT=structural, captures `lir.checkpoint,lir.pass` via ROC_OBSERVE.
# Returns the compiler's exit status.
roc_observe_lir_passes() {
	local work_dir="$1"
	local file_arg="$2"
	local dump_file="$3"
	local log_file="$4"
	shift 4
	local rc=0
	if [[ "${ROC_TRANSPORT:-legacy}" == "structural" ]]; then
		rm -f "$dump_file"
		(cd "$work_dir" && ROC_OBSERVE="lir.checkpoint,lir.pass@${dump_file}" "$ROC" test --no-cache --opt=speed "$@" "$file_arg") >"$log_file" 2>&1 || rc=$?
	else
		(cd "$work_dir" && ROC_LIR_PASS_DUMP="$dump_file" "$ROC" test --no-cache --opt=speed "$@" "$file_arg") >"$log_file" 2>&1 || rc=$?
	fi
	return "$rc"
}

# Capture Monotype Lifted IR exports into <export_dir> for a roc subcommand.
# Usage: roc_observe_lifted_ir <work_dir> <export_dir> <timeout_secs> <log_file> <roc_subcmd...>
# Returns the compiler's exit status.
roc_observe_lifted_ir() {
	local work_dir="$1"
	local export_dir="$2"
	local limit="$3"
	local log_file="$4"
	shift 4
	local rc=0
	(cd "$work_dir" && ROC_LIFTED_IR_EXPORT="$export_dir" timeout "$limit" "$ROC" "$@") >"$log_file" 2>&1 || rc=$?
	return "$rc"
}

# Capture a unified `ROC_OBSERVE` structural observation stream into <obs_file>.
# Usage: roc_observe_structural <work_dir> <points_or_empty> <obs_file> <log_file> <roc_subcmd...>
# Returns the compiler's exit status.
roc_observe_structural() {
	local work_dir="$1"
	local points="$2"
	local obs_file="$3"
	local log_file="$4"
	shift 4
	rm -f "$obs_file"
	local spec="$obs_file"
	if [[ -n "$points" ]]; then
		spec="${points}@${obs_file}"
	fi
	local rc=0
	(cd "$work_dir" && ROC_OBSERVE="$spec" "$ROC" "$@") >"$log_file" 2>&1 || rc=$?
	return "$rc"
}
