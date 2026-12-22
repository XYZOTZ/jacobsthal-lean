from oscillation import Bounds, S, integer, ln


def euler_exp():
    n = 100000
    h = sum(S // j for j in range(1, n + 1))
    gamma = Bounds(h, h + n) - ln(n) - Bounds(S // (2 * (n + 1)), -(-S // (2 * n)))
    if not 0 < gamma.lo <= gamma.hi < S:
        raise ArithmeticError(gamma)
    # 指数函数用正项展开，剩余部分小于一个整数单位。
    total = term = integer(1)
    for j in range(1, 25):
        term = (term * gamma).divide(j)
        total += term
    return total + Bounds(0, 1)


def ratio(x, y):
    if y.lo <= 0:
        raise ArithmeticError(y)
    return x * Bounds(S * S // y.hi, -(-S * S // y.lo))


def shift(a, b, eg):
    if not 2 * b <= a <= 3 * b or b <= 0:
        raise ValueError((a, b))
    k = integer(a).divide(b)
    u = ln(a) - ln(b)
    integral = (
        integer(2)
        - k.divide(4)
        - (k * u).scale(3).divide(2)
        + (k * u * u).divide(2)
        + integer(11 * b).divide(12 * a)
    )
    mean = (eg * (eg - integer(1))).scale(4) - integer(1)
    coefficient = k + ratio(k * integral, mean)
    print("分界", a, b, "积分", integral, "平均量", mean, "系数", coefficient)
    return coefficient


if __name__ == "__main__":
    eg = euler_exp()
    print("欧拉常数的指数", eg)
    low = shift(2, 1, eg)
    high = shift(2219, 1000, eg)
    if low.lo * 100000 <= 215744 * S or high.lo * 100000 <= 217535 * S:
        raise ArithmeticError((low, high))
