import Base

main! = |_| {
	v = Base.Vault.seal(Base.base_secret, 3.I64)
	echo!(v.salt.to_str())
	Ok({})
}
