State : { nums : List(U64), names : List(Str), count : U64 }

step : State, U64 -> Try(State, Str)
step = |st, i| {
	nums = List.append(st.nums, i)
	nums2 = match List.set(nums, 0, i + 1) {
		Ok(updated) => updated
		Err(_) => List.with_capacity(4)
	}
	Ok({ nums: nums2, names: List.append(st.names, "x"), count: st.count + 1 })
}

run : U64 -> U64
run = |n| {
	var $st = { nums: List.with_capacity(8), names: List.with_capacity(8), count: 0 }
	var $i = 0
	while $i < n {
		$st = match step($st, $i) {
			Ok(next) => next
			Err(_) => { nums: List.with_capacity(8), names: List.with_capacity(8), count: 0 }
		}
		$i = $i + 1
	}
	List.len($st.nums) + List.len($st.names) + $st.count
}

expect run(5) == 15
