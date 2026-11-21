from std.ffi import external_call, c_int
from std.memory import Layout, alloc


def main() raises:
    var a = alloc(Layout[UInt8](length=16)).unsafe_leak()
    var b = alloc(Layout[UInt8](length=16)).unsafe_leak()
    external_call["__gmpz_init", NoneType](a)
    external_call["__gmpz_init", NoneType](b)
    external_call["__gmpz_ui_pow_ui", NoneType](a, UInt64(3), UInt64(1000))
    external_call["__gmpz_ui_pow_ui", NoneType](b, UInt64(2), UInt64(1500))
    external_call["__gmpz_mul", NoneType](a, a, b)
    var bits = external_call["__gmpz_sizeinbase", Int](a, c_int(2))
    var digits = external_call["__gmpz_sizeinbase", Int](a, c_int(10))
    print("bits", bits, "decimal digits", digits)
