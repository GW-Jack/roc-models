# expect: pass clean
# https://github.com/roc-lang/roc/issues/13359 (fixed by #13388): `roc test` used to panic on a function whose
# constant block performs an effect.
f = |_a| {
    echo!("x")
    4
}

main! = |_args| {
    echo!(Str.inspect(f(1)))
    Ok({})
}
