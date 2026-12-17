"""Small direct experiments, independent of the transition constructors."""
from fractions import Fraction
from itertools import product
from math import prod

from carries import dot, multiply, power
from grandparents import count_nn
from limits import Model


def revadd(x):
    return x + int(str(x)[::-1])


def examples():
    assert [revadd(x) for x in (59, 154, 605, 1010)] == [154, 605, 1111, 1111]
    for strict, sizes in [(False, [1, 10, 14, 10, 9, 1, 1, 1, 1]),
                          (True, [1, 10, 13, 4])]:
        level = {1111}
        counts = []
        while level:
            counts.append(len(level))
            level = {x for x in range(1, 1111) if revadd(x) in level
                     and (not strict or str(x) != str(x)[::-1])}
        assert counts == sizes
    assert revadd(732189) == 1713426 and revadd(1713426) == 7956597
    assert revadd(400100000000) == 400100001004
    code = "400100001004"
    assert code == code[::-1] and "00100" in code[:6]
    assert int(code[0])*prod(int(d)+1 for d in code[1:6]) == 8
    print("Worked examples verified.")


def ten_phase(b, n):
    """GN target count for n seed digits using the closed matrix formula."""
    pairs = n // 2
    assert pairs >= 2
    if n % 2:
        z = [(b-i+1)//2 if b % 2 else b-i for i in range(b)]
    else:
        z = [int(2*i < b) for i in range(b)]
    matrix = [range(b-i) for i in range(b)]
    return dot(list(range(b-1, -1, -1)), power(matrix, pairs-2, z))


def numbers():
    for h, rounded in ((50, 4063), (500, 237)):
        same = count_nn(h)
        upper = same + ten_phase(10, 2*h-1) + 2**(h-1)
        total = 9*10**(h-1)
        assert (2*rounded-1)*total < 20000*same <= 20000*upper < (2*rounded+1)*total

    # Column ratios enclose rho.
    matrix = [range(10-i) for i in range(10)]
    v = power(matrix, 70)
    ratios = [Fraction(x, y) for x, y in zip(multiply(matrix, v), v)]
    lo, hi = min(ratios), max(ratios)
    assert Fraction("6.6907449998") < lo <= hi < Fraction("6.6907449999")
    print("Displayed decimal approximations verified.")


def brute_gn():
    for b in range(3, 11):
        for length in (4, 5):
            targets = set()
            for digits in product(*([range(1, b)] + [range(b)]*(length-1))):
                value = sum((x+y)*b**i for i, (x, y) in enumerate(zip(digits, digits[::-1])))
                if value < b**length:
                    continue
                rev, y = 0, value
                while y:
                    y, rem = divmod(y, b)
                    rev = rev*b+rem
                z = value+rev
                if z >= b**(length+1):
                    continue
                rev, y = 0, z
                while y:
                    y, rem = divmod(y, b)
                    rev = rev*b+rem
                if rev == z:
                    targets.add(z)
            assert len(targets) == ten_phase(b, length)
    print("Distinct GN targets match direct reversal in bases 3 through 10, both parities.")


def model_targets(model, n):
    """Enumerate half-words accepted by the phase model for a small seed length."""
    frontier = [(10*x+x+i, i, model.fw[i](model.first[x]))
                for x in range(1, 10) for i in range(10-x)]
    for _ in range(n//2-2):
        frontier = [(10*w+i+j, j, model.fw[j](mask)) for w, i, mask in frontier
                    if mask for j in range(10-i)]
    if n % 2:
        return {10*w+i+d for w, i, mask in frontier for d in range(10-i)
                if mask & model.middle[d]}
    return {10*w+2*i for w, i, mask in frontier if i < 5 and mask & model.diagonal}


def brute_long():
    models = {k: Model(k) for k in (3, 4)}
    for n in range(4, 9):
        # One representative per vector of reflected sums suffices from step 1 on.
        # Leading sums larger than 2 cannot yield three initial N steps in a
        # successful N^a GN word because their outer sum would exceed 18.
        targets = {3: set(), 4: set()}
        for s in product(range(1, 3), *([range(19)]*(n//2-1))):
            first = sum(x*(10**i + 10**(n-i-1)) for i, x in enumerate(s))
            for center in range(10 if n % 2 else 1):
                y = first + 2*center*10**(n//2)
                for k in range(1, 5):
                    if y >= 10**n:
                        break
                    y = revadd(y)
                    if k >= 3 and y >= 10**n:
                        z = str(revadd(y))
                        if len(z) == n+1 and z == z[::-1]:
                            targets[k].add(int(z[:n//2+1]))
        for k, model in models.items():
            assert targets[k] == model_targets(model, n)
    print("The phase model agrees target by target with direct sums for seed lengths 4 through 8.")


def check():
    examples()
    numbers()
    brute_gn()
    brute_long()


if __name__ == "__main__":
    check()
