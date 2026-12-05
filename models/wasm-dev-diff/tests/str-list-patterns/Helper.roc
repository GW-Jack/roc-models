Helper :: [].{
	parse_guarded : Str -> Str
	parse_guarded = |s| match s {
		"${lhs}:${mid}:${rhs}" if Str.count_utf8_bytes(mid) >= 3 => "${lhs}|${mid}|${rhs}"
		"${a}-${b}" if Str.count_utf8_bytes(a) > 0 => "${b}/${a}"
		other => "MISS(${other})"
	}

	slice_middle : List(Str) -> Str
	slice_middle = |xs| match xs {
		[first, .. as mid, last] => "${first}<${Str.join_with(mid, ",")}>${last}"
		[only] => "ONE(${only})"
		[] => "EMPTY"
	}
}
