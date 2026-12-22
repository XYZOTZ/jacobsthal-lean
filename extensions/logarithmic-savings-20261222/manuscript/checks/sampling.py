from collections import Counter
from itertools import product
from math import gcd, lcm, prod

# 基础素数为 2、3，抽样素数为 5、7、11。每层独立选择，概率为 3/(2t)。
primes = (5, 7, 11)
levels = 3
den = prod(primes)
samples = [
    (
        frozenset(t for t, ok in zip(primes, mask) if ok),
        prod(3 if ok else 2 * t - 3 for t, ok in zip(primes, mask)),
    )
    for mask in product((0, 1), repeat=len(primes))
]
mass = prod(2 * t for t in primes)
assert sum(weight for _, weight in samples) == mass


def make_tree(length, lower):
    # 指数端点为 log_3(11)。把 r≥3x 乘以 100 后取 3 的幂，完全用整数比较。
    assert (length**100) * 3**199 >= (11 ** (200 if lower else 100))
    families = [[] for _ in range(levels + 1)]
    children = {}

    def visit(path):
        depth = len(path)
        here = lower ^ bool(depth % 2)
        if depth == levels:
            return 0 if here else den
        value = den
        chosen = []
        for t in primes:
            if path and path[-1] <= t:
                continue
            if not here and length**100 * 3 ** (199 + 100 * depth) < (prod(path) * t**3) ** 100:
                continue
            child = visit(path + (t,))
            if here or child > 0:
                chosen.append(t)
                assert child % t == 0
                value -= child // t
        children[path] = chosen
        return value

    ref = visit(())
    families[0].append(())
    for depth in range(levels):
        for path in families[depth]:
            families[depth + 1].extend(path + (t,) for t in children[path])
    expansion = sum(
        (-1) ** m * (den // prod(path))
        for m, family in enumerate(families)
        if m < levels or not (lower ^ bool(m % 2))
        for path in family
    )
    assert ref == expansion
    return families, children


def step_moments(values):
    # 下一层的全部 8 种选择，包括再选到以前用过的素数。
    total = sum(values.values())
    first = second = 0
    for sample, weight in samples:
        observed = sum(2 * t * values[t] for t in sample)
        first += observed * weight
        second += (observed - 3 * total) ** 2 * weight
    assert first == 3 * mass * total
    assert second == 3 * mass * sum((2 * t - 3) * y * y for t, y in values.items())
    return second


def pairs(length, step):
    q = (length - 1) // step
    return length + 2 * length * q - step * q * (q + 1)


def check(length, lower):
    families, children = make_tree(length, lower)
    powers = {
        (t, v): sum(1 << j for j in range(v, length, t)) for t in (2, 3, *primes) for v in range(t)
    }
    full = (1 << length) - 1
    sums = Counter()
    products = Counter()
    decisions = 0
    comparisons = Counter()
    variances = {}
    shapes = [[] for _ in range(levels)]
    for m in range(levels):
        for history in product(samples, repeat=m):
            shapes[m].append(
                tuple(
                    (path, prod(2 * t for t in path))
                    for path in families[m]
                    if all(t in choice[0] for t, choice in zip(path, history))
                )
            )
    for classes in product(*(range(t) for t in (2, 3, *primes))):
        hit = {t: powers[t, v] for t, v in zip((2, 3, *primes), classes)}
        base = full & ~hit[2] & ~hit[3]
        counts = {}
        survivors = {}
        for family in families:
            for path in family:
                mask = base
                for t in path:
                    mask &= hit[t]
                counts[path] = mask.bit_count()
                sums[path] += counts[path]
                # 直接删去所有更小素数的命中位置，不使用递推值。
                cutoff = path[-1] if path else 12
                for t in primes:
                    if t < cutoff:
                        mask &= ~hit[t]
                survivors[path] = mask.bit_count()
        for x, y in product(counts, repeat=2):
            products[x, y] += counts[x] * counts[y]
        for m in range(levels):
            here = lower ^ bool(m % 2)
            for selected in shapes[m]:
                actual = sum(cost * survivors[path] for path, cost in selected)
                current = sum(cost * counts[path] for path, cost in selected)
                values = dict.fromkeys(primes, 0)
                for path, cost in selected:
                    for t in children[path]:
                        values[t] += cost * survivors[path + (t,)]
                difference = (current - sum(values.values()) - actual) * (-1) ** m
                assert difference <= 0 if lower else difference >= 0
                if here:
                    assert difference == 0
                comparisons["strict" if difference else "equal"] += 1
                assert sum(values.values()) <= current
                key = tuple(values.values())
                if key not in variances:
                    variances[key] = step_moments(values)
                influence = max(2 * t * y for t, y in values.items())
                assert variances[key] <= 3 * mass * influence * current
                decisions += 1
    # 两个位置同时避开 2、3 的命中类，要求同奇偶。
    # 若还模 3 相同则有两种合法选择，否则只有一种。
    for path in sums:
        assert sums[path] == length * 2 * den // prod(path)
    for (x, y), value in products.items():
        u, v = prod(x), prod(y)
        common = gcd(u, v)
        expected = (pairs(length, 2 * common) + pairs(length, 6 * common)) * (den // lcm(u, v))
        assert value == expected
    print(
        length,
        "下界" if lower else "上界",
        list(map(len, families)),
        decisions,
        comparisons["strict"],
        len(products),
    )
    return decisions


if __name__ == "__main__":
    count = sum(check(length, lower) for length in (61, 157) for lower in (True, False))
    print("逐层比较总数", count)
