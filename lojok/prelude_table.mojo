"""Digests of the definitions lojok replaces by native code, as Lean's own
releases have them. Written by scripts/prelude_table.py; see prelude.mojo."""


def known_digests() -> List[String]:
    return [
        "285ffe22b046bd462b08191bab7ae88f2f731c504e7d342ad4183db14563d3aa",  # ByteArray.getAsNat! 4.38.0-rc1
        "605bdd0456141ba01e9ef7164954ff2a76faf75a6de0abbacf3a12c16ce6a746",  # ByteArray.size 4.38.0-rc1
        "3c6c234e862290ae35174741611df51c50b10da96977392cc38d26b4c66b290e",  # Nat.add 4.34.0-rc2 4.34.1 4.35.0 4.36.0 4.37.0
        "77c92b4a6ac5ce3ba4bdcbc1d1332726d668862f3d4104fa92758fb1ff395857",  # Nat.add 4.38.0-rc1
        "8876cf5c498ab3fcbdd91212c456b030cb35a979aecdf635516749cc44b45712",  # Nat.beq 4.34.0-rc2 4.34.1 4.35.0 4.36.0 4.37.0
        "d8e884ce68c090f1391b4812dbf08fa0cb5f63c8d159d5bd71f4dd2111be8dd5",  # Nat.beq 4.38.0-rc1
        "d277b311a33001ddb58b99610382d794cf11575d4833ab9e65335ad8f9285b74",  # Nat.ble 4.34.0-rc2 4.34.1 4.35.0 4.36.0 4.37.0
        "33ffd6e0cc72279d81b6e00d194e03860e00794dbae0bfcab2d839636bac9f91",  # Nat.ble 4.38.0-rc1
        "c51d2527bc00a50f4c9307e7e84ce791dd292650c49e529077ea6a166e708c77",  # Nat.div 4.34.0-rc2 4.34.1
        "0baa27bcff35cde594cc176bd5fdd9afd0606de3ca280738b9220d9e85e8d1b1",  # Nat.div 4.35.0 4.36.0 4.37.0
        "c718488ae6427c1dc73170233d47fb7d44c11f5bafeb35f92bdbbe170d2e01ef",  # Nat.div 4.38.0-rc1
        "aa197a20068cc0c806cca43063980c0bfa3f948f79bfaf671f67227337c7ff08",  # Nat.gcd 4.34.0-rc2 4.34.1
        "e162844d73680e8b389c8d1cb7edbffaadf51b4e510ae85f8004bc9849096742",  # Nat.gcd 4.35.0 4.36.0
        "93ec8556e4111d9906332214ccbfede0c395b53aa640101977a0ae2be8926298",  # Nat.gcd 4.37.0
        "e52a3237703f43a7d955cf043f8b6951d245cc1ee4fd0427abc18579056d10a5",  # Nat.gcd 4.38.0-rc1
        "f96b1a0e1d18e30bd9961a3259ba2f6fd7e79d62db24e9c73be001b510a598c1",  # Nat.land 4.34.0-rc2 4.34.1
        "1bea3c74ec919b800c0a6b56a9bf1c8d7dc130b986e785efb6ecff4adeac5baf",  # Nat.land 4.35.0 4.36.0
        "e006f028025fd7677122c7c9c256fa9fd0bf6c21a254956977ae56b0af9aa8a6",  # Nat.land 4.37.0
        "e8bcdc460066a0fc23c47ece4ceb92b49eda8228459927ea78a0c3779a442aa1",  # Nat.land 4.38.0-rc1
        "69097c9f29f76271f6d1f9d2d8736a24c7e77d95f2df7e0ed5e2090691af5ed0",  # Nat.lor 4.34.0-rc2 4.34.1
        "a5ae89911848ab38518119a374c7154aed9ea087859750a82728903419289086",  # Nat.lor 4.35.0 4.36.0
        "498447fb273f0fc4fe770ab7c48f39430f8c0ce510f167a747cd03961254686c",  # Nat.lor 4.37.0
        "f4193c406e9668ffb7bd797f9f58c530da01be2abe3decdcd3f951d157f001f3",  # Nat.lor 4.38.0-rc1
        "9c1334c3d5b3b598e1d11fda2597fe3ba8d1965861b7bd7b7e7b679c7145a9e8",  # Nat.mod 4.34.0-rc2 4.34.1
        "70966f0bb9021ad4c5f120a6a2ceae393ee280475716f4b6ece882e59fd6d708",  # Nat.mod 4.35.0 4.36.0 4.37.0
        "a63f868f8d8196b113fde088c13587e3be7f49b4993b82fd06aae94b232f48b1",  # Nat.mod 4.38.0-rc1
        "c4ff0c551c6c9d03310d9924a60fcd99d8b04eef0839724ac540f7748e9e7588",  # Nat.mul 4.34.0-rc2 4.34.1 4.35.0 4.36.0 4.37.0
        "b08526c31454f55a72a8edca34d56170c21a97ae235521afb6013e6039ae8d28",  # Nat.mul 4.38.0-rc1
        "c69bb34bb9d2d047603756d723b8d62cdddea0d06f9ea9946366d245c87ceaca",  # Nat.pow 4.34.0-rc2 4.34.1 4.35.0 4.36.0 4.37.0
        "8c7eb4833aabe02f69953fc2566f6b2f580b750a2584ecc9b889aba6b136b947",  # Nat.pow 4.38.0-rc1
        "c59ee2a79b438e610dc3a7fbedb6498961c5943600fab40b7974ca0ef0591714",  # Nat.shiftLeft 4.34.0-rc2 4.34.1 4.35.0 4.36.0 4.37.0
        "952498daa840ff7254a47f5bcd997c7789cb155a3825de856dd66e303ad714eb",  # Nat.shiftLeft 4.38.0-rc1
        "536d5300d8583d1decd506d93e7a91a2912aaef0dd3f85086b12a559976dcf15",  # Nat.shiftRight 4.34.0-rc2 4.34.1
        "8aeb085e4e7d1bbcb95646523a4d189e666d1bb33d47ac65ce2dc17f3243c0e2",  # Nat.shiftRight 4.35.0 4.36.0 4.37.0
        "06a098a7fe9ede2bed92468a415265fe97b447cb14f87f928bed275f46f7bc51",  # Nat.shiftRight 4.38.0-rc1
        "e82936154f8b30dae5c5883de141597d3e189de46d2c1fbb5b014a566949f6e1",  # Nat.sub 4.34.0-rc2 4.34.1 4.35.0 4.36.0 4.37.0
        "a79dafa622b28c646c88f2b85bb575bb25284499bfaeb316ffc3e57b49463945",  # Nat.sub 4.38.0-rc1
        "d3007acd12015fe98abb063ace47cae352111dfff052117015ff591b0062a97b",  # Nat.xor 4.34.0-rc2 4.34.1
        "d6bb202b145ba1cce5f9e5e53e9af5b2457e0ef2579697febb8e8c22191ce062",  # Nat.xor 4.35.0 4.36.0
        "8f73e63c408bdebe1eebd3eb5cd1e33517c741e7d88847ca76992b568c70dc23",  # Nat.xor 4.37.0
        "b72b4fa907c0cfea0a9bba5f163bed0a6bd49fdc707cf718becba50b561a34fb",  # Nat.xor 4.38.0-rc1
        "a1319ab33b90c4287cbbf21de3386e79708cc46c0b9640a45f8cb2cc932909a7",  # String.ofList 4.34.0-rc2 4.34.1
        "c1ad6a0dc62b6fda936dd45fb48c9a24502ffea862f1905275a6c55f9246bfa9",  # String.ofList 4.35.0 4.36.0
        "9b24ccd50441f29c03cd1a2d0c8cece6f3c56217b1f75a8fa582bc96b8a433df",  # String.ofList 4.37.0
        "f0b22316c35fff569c95ebde5a85414b8c2537090103dc6f3bcb65dd8aab5d41",  # String.ofList 4.38.0-rc1
    ]
