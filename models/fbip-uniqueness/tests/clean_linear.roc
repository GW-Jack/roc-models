State : { nums : List(U64), names : List(Str), count : U64 }

Wrap := [Live(State), Empty]

apply_state : State, (State -> State) -> State
apply_state = |st, f| f(st)

step : State, U64 -> State
step = |st, i| {
	nums = List.append(st.nums, i)
	names = List.append(st.names, "item")
	{ nums, names, count: st.count + 1 }
}

update_first : List(U64), U64 -> List(U64)
update_first = |xs, v| {
	match List.set(xs, 0, v) {
		Ok(updated) => updated
		Err(_) => List.with_capacity(4)
	}
}

run : U64 -> U64
run = |n| {
	init : State
	init = { nums: List.with_capacity(8), names: List.with_capacity(8), count: 0 }
	var $w = Wrap.Live(init)
	var $i = 0
	while $i < n {
		$w = match $w {
			Live(st) => {
				st1 = step(st, $i)
				st2 = apply_state(st1, |s| {
					nums: update_first(s.nums, $i + 10),
					names: s.names,
					count: s.count,
				})
				Wrap.Live(st2)
			}
			Empty => Wrap.Empty
		}
		$i = $i + 1
	}
	match $w {
		Live(st) => {
			first = match List.get(st.nums, 0) {
				Ok(v) => v
				Err(_) => 0
			}
			List.len(st.nums) + List.len(st.names) + st.count + first
		}
		Empty => 0
	}
}

expect run(5) == 29
