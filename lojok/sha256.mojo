"""SHA-256 (FIPS 180-4) of a byte list."""

comptime _K: List[UInt32] = [
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
    0xA2BFE8A1, 0xA81A664B, 0xC24B8B70, 0xC76C51A3, 0xD192E819, 0xD6990624, 0xF40E3585, 0x106AA070,
    0x19A4C116, 0x1E376C08, 0x2748774C, 0x34B0BCB5, 0x391C0CB3, 0x4ED8AA4A, 0x5B9CCA4F, 0x682E6FF3,
    0x748F82EE, 0x78A5636F, 0x84C87814, 0x8CC70208, 0x90BEFFFA, 0xA4506CEB, 0xBEF9A3F7, 0xC67178F2,
]


@always_inline
def _rotr(x: UInt32, n: UInt32) -> UInt32:
    return (x >> n) | (x << (32 - n))


def sha256_hex(data: List[UInt8]) -> String:
    var k = materialize[_K]()
    var h: List[UInt32] = [
        0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
    ]
    var n = len(data)
    var total = (n + 9 + 63) // 64 * 64
    var bits = UInt64(n) * 8
    var w = List[UInt32](length=64, fill=0)
    for off in range(0, total, 64):
        for i in range(16):
            var x = UInt32(0)
            for j in range(4):
                var p = off + 4 * i + j
                var b = UInt32(0)
                if p < n:
                    b = UInt32(data[p])
                elif p == n:
                    b = 0x80
                elif p >= total - 8:
                    b = UInt32((bits >> UInt64(8 * (total - 1 - p))) & 0xFF)
                x = (x << 8) | b
            w[i] = x
        for i in range(16, 64):
            var a = w[i - 15]
            var b = w[i - 2]
            var s0 = _rotr(a, 7) ^ _rotr(a, 18) ^ (a >> 3)
            var s1 = _rotr(b, 17) ^ _rotr(b, 19) ^ (b >> 10)
            w[i] = w[i - 16] + s0 + w[i - 7] + s1
        var v = h.copy()
        for i in range(64):
            var s1 = _rotr(v[4], 6) ^ _rotr(v[4], 11) ^ _rotr(v[4], 25)
            var ch = (v[4] & v[5]) ^ (~v[4] & v[6])
            var t1 = v[7] + s1 + ch + k[i] + w[i]
            var s0 = _rotr(v[0], 2) ^ _rotr(v[0], 13) ^ _rotr(v[0], 22)
            var t2 = s0 + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]))
            v[7] = v[6]
            v[6] = v[5]
            v[5] = v[4]
            v[4] = v[3] + t1
            v[3] = v[2]
            v[2] = v[1]
            v[1] = v[0]
            v[0] = t1 + t2
        for i in range(8):
            h[i] += v[i]
    var digits = "0123456789abcdef".as_bytes()
    var out = List[UInt8]()
    for x in h:
        for j in range(8):
            out.append(digits[Int((x >> UInt32(28 - 4 * j)) & 0xF)])
    return String(unsafe_from_utf8=Span(out))
