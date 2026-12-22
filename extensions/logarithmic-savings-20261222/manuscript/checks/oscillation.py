from dataclasses import dataclass
from math import isqrt

S = 10**20

@dataclass(frozen=True, slots=True)
class Bounds:
    lo: int
    hi: int

    def __add__(self, other):
        return Bounds(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Bounds(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        v = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Bounds(min(v) // S, -(-max(v) // S))

    def scale(self, n):
        if n >= 0:
            return Bounds(self.lo * n, self.hi * n)
        return Bounds(self.hi * n, self.lo * n)

    def divide(self, n):
        if n <= 0:
            raise ValueError(n)
        return Bounds(self.lo // n, -(-self.hi // n))

    def __str__(self):
        return f"[{self.lo}, {self.hi}] / {S}"


def integer(n):
    return Bounds(S * n, S * n)


def root(a, b):
    t = isqrt(S * S * a // b)
    return Bounds(t, t + 1)


def small_log(a, b):
    # 1 <= a/b <= 2。以不超过 1/3 的参数展开，保留 24 项。
    if not b <= a <= 2 * b:
        raise ValueError((a, b))
    v = (a - b) * S // (a + b)
    power = v
    total = 0
    for i in range(1, 49, 2):
        total += 2 * power // i
        power = power * v * v // (S * S)
    return Bounds(total, total + 200)


LOG_TWO = small_log(2, 1)


def ln(n):
    shift = n.bit_length() - 1
    return LOG_TWO.scale(shift) + small_log(n, 1 << shift)


