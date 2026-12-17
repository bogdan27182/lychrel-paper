"""Last-gain graph bounds and the two-gain obstruction."""
from itertools import product

from carries import column, multiply, neutral, power


def projection(m, b=10):
    """Project a G triple to its phase, retaining m intermediate N carry pairs.

    Each distinct pair (output digit, projected destination) gives one edge.
    """
    projected = [set() for _ in range((b+2) * 4**m)]
    for cut in range(4**m):
        for a, e, z in product((0, 1), (0, 1), range(b)):
            index = (b+2)*cut + 1 + z + a - e
            for raw in range(2*b-1):
                for left, right, low, u in column(raw, a, e, b):
                    phase = right + low - u
                    for d, j, _ in neutral(z+left, cut, m, b):
                        if d < b:
                            projected[index].add((d, (b+2)*j + 1 + phase))
    return [[j for d, j in edges] for edges in projected]


def check_gn_automaton():
    """Compare the symbolic phase table to literal atoms, including the centers."""
    for b in range(3, 21):
        states = list(product((0, 1), (0, 1), range(b)))
        core = [{(a, e, z) for a, e, z in states if z+a-e == i} for i in range(b)]
        leading = [{(a, e, z) for a, e, z in states if a == 1 and z-e == i}
                   for i in range(b)]

        def row(atoms, exterior=False):
            result = [set() for _ in range(b)]
            for a, e, z in atoms:
                for raw in range(int(exterior), 2*b-1):
                    for left, right, low, u in column(raw, a, e, b):
                        if z+left < b:
                            result[z+left].add((low, u, right))
            return result

        def centers(atoms):
            even, odd = set(), set()
            for a, e, z in atoms:
                if a == e and 2*z < b:
                    even.add(2*z)
                for x in range(b):
                    high, y = divmod(2*x+a, b)
                    if high == e and y+z < b:
                        odd.add(y+z)
            return even, odd

        assert row({(0, 1, 1)}, True) == [set()] + leading[:-1]
        assert centers(leading[-1]) == (set(), set())
        for i in range(b):
            for atoms, phase in ((core[i], i), (leading[i], i+1)):
                for d, dest in enumerate(row(atoms)):
                    if d >= phase:
                        assert dest == core[d-phase]
                    elif d == phase-1:
                        assert dest == leading[-1]
                    else:
                        assert not dest
            even, odd = centers(core[i])
            assert even == ({2*i} if 2*i < b else set())
            assert odd == set(range(i, b, 2 if b % 2 else 1))
    print("The phase transition and center tables agree with literal columns in bases 3 to 20.")


def check_short():
    sizes = {1: (48, 302), 2: (192, 1212), 3: (768, 4856)}
    for m, size in sizes.items():
        rows = projection(m)
        assert (len(rows), sum(map(len, rows))) == size
        v = power(rows, 23)
        assert all(100*x <= 653*y for x, y in zip(multiply(rows, v), v))
    print("Growth bound 6.53 verified for the three projected graphs.")


def inverse_columns(gain):
    """Index the column rule by emitted sum, to read from target to source."""
    table = {}
    for a, e, pending in product(range(2), range(2), range(10 if gain else 1)):
        rows = [[] for _ in range(19)]
        for raw in range(19):
            for left, right, low, u in column(raw, a, e):
                emitted = left + (pending if gain else right)
                rows[emitted].append((raw, (low, u, right if gain else 0)))
        table[a, e, pending] = rows
    return table


def inverse_steps(digit, state, tables, out=()):
    if not tables:
        yield out
        return
    for raw, target in tables[-1][state[-1]][digit]:
        yield from inverse_steps(raw, state[:-1], tables[:-1], (target,) + out)


def check_word():
    word = "0999909988990997746299671253"
    gain = inverse_columns(True)
    same = inverse_columns(False)
    deaths = []
    for t in range(5):
        machines = (gain,) + (same,)*t + (gain,)
        layer = product(*machines)
        for pos, d in enumerate(map(int, word), 1):
            layer = {v for s in layer for v in inverse_steps(d, s, machines)}
            if not layer:
                deaths.append(pos)
                break
    assert deaths == [9, 16, 16, 27, 28]
    phase = 0
    for digit in map(int, word):
        phase = digit - phase
        assert 0 <= phase < 10
    assert phase == 0
    print("Two-gain word verified. First empty positions", deaths)


if __name__ == "__main__":
    check_gn_automaton()
    check_short()
    check_word()
