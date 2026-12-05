ref.Prog(
    abi_cases=[
        ref.AbiCase(
            items=[
                ref.AbiItem(
                    tag=7,
                    v_u8=0x0102030405060708090A0B0C0D0E0F10,
                    v_i32=ref.simd_pack("I32x4", [-2147483648, -1, 0, 2147483647]),
                    big_u=(1 << 64) - 1,
                    big_i=ref.I128_MIN,
                    flt32=0x80000000,
                    flt64=0x3FF8000000000000,
                    note="hello",
                ),
                ref.AbiItem(
                    tag=255,
                    v_u8=ref.MASK128,
                    v_i32=ref.simd_pack("I32x4", [1, -2, 3, -4]),
                    big_u=ref.U128_MAX,
                    big_i=ref.I128_MAX,
                    flt32=0x00000001,
                    flt64=0x47EFFFFFE0000001,
                    note="0123456789abcdef0123456789",
                ),
                ref.AbiItem(
                    tag=0,
                    v_u8=0,
                    v_i32=0,
                    big_u=1 << 64,
                    big_i=-(1 << 64),
                    flt32=0x3F800000,
                    flt64=0xBFF0000000000000,
                    note="",
                ),
            ],
            cap_vec=0xAABBCCDDEEFF00112233445566778899,
            cap_big=(1 << 64) + 17,
            cap_f64=0x3FE0000000000000,
            cap_tag=13,
            cap_note="cap",
            shift_amt=7,
            use_box=True,
            use_tag_union=True,
        )
    ]
)
