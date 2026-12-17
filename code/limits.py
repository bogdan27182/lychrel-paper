"""Finite two-sided certificates for the N^a GN counts, a=3,4 in base ten.

All intervals are rational. No sampling or floating-point calculation is used.
"""
from collections import Counter, deque
from fractions import Fraction

from carries import bits, column, neutral


def union_map(rows):
    """Apply a relation on bit sets, using one lookup per eight input atoms."""
    tables = []
    for pos in range(0, len(rows), 8):
        tab = [0]
        for x in rows[pos:pos+8]:
            tab += [t | x for t in tab]
        tables.append(tab)

    def convert(mask):
        result = 0
        for tab in tables:
            if not mask:
                break
            result |= tab[mask & 255]
            mask >>= 8
        assert not mask
        return result

    return convert


class Model:
    """One indexed relation per destination phase j.

    The low two bits of the atom code contain the gain's carry pair.
    The preceding N layers use the remaining bit pairs in chronological
    order, earliest first, starting immediately above the gain bits.
    In phase i the pending digit is i+e-a, so we need no bits for it.
    """

    def __init__(self, k):
        self.k = k
        self.n = n = 4**(k+1)
        self.atoms = [0]*10
        rows = [[0]*n for _ in range(10)]
        cols = [[0]*n for _ in range(10)]
        self.first = [0]*10
        self.mark = [[[] for _ in range(n)] for _ in range(2)]
        for t in range(n):
            a, e = divmod(t % 4, 2)
            for i in range(10):
                if 0 <= i + e - a < 10:
                    self.atoms[i] |= 1 << t
            for raw in range(19):
                for r, h, flags in neutral(raw, t // 4, k):
                    for left, right, low, u in column(r, a, e):
                        j = right + low - u
                        if not 0 <= j < 10:
                            continue  # exceptional phases cannot close in GN
                        assert low == e and r == j + 9*e
                        assert left == j + a - e and right == j + u - e
                        dest = 4*h + 2*low + u
                        rows[j][t] |= 1 << dest
                        cols[j][dest] |= 1 << t
                        # Exterior: k zero N cuts followed by (0,1,1).
                        if t == 1 and raw:
                            assert j == 1 + left
                            self.first[j] |= 1 << dest
                        if j < 2:
                            mark = 2*flags + int(r not in (0, 11))
                            self.mark[j][t].append((dest, mark))
        self.fw = list(map(union_map, rows))
        self.bw = list(map(union_map, cols))
        self.diagonal = 0
        self.middle = [0]*10  # odd-seed center digit minus its phase
        for t in range(n):
            cut = [(t // 4**j) % 4 for j in range(1, k+1)] + [t % 4]
            if all(p in (0, 3) for p in cut):
                self.diagonal |= 1 << t
            for x in range(10):
                y = x
                for pair in cut:
                    a, e = divmod(pair, 2)
                    carry, y = divmod(2*y + a, 10)
                    if carry != e:
                        break
                else:
                    offset = y + e - a
                    if 0 <= offset < 10:
                        self.middle[offset] |= 1 << t
        assert self.first[0] == 0
        for i in range(10):
            assert self.atoms[i].bit_count() == (3 if i in (0, 9) else 4) * 4**k
            for j in range(10-i):
                assert self.fw[j](self.atoms[i]) & ~self.atoms[j] == 0

    def reset(self):
        m, size, length = {3: (18, 150, 10), 4: (26, 571, 18)}[self.k]

        def pair(mask):
            return self.fw[0](self.fw[1](mask))

        def run(mask):
            for _ in range(m // 2):
                mask = pair(mask)
            return mask

        # 1 is the singleton with atom code 0 (the pivot).
        common = run(1)
        assert common & 1 and common.bit_count() == size
        assert pair(common) == common
        assert all(run(1 << t) in (0, common) for t in bits(self.atoms[0]))
        assert run(self.fw[0](self.first[8])) == common  # 88 followed by m ones
        assert common & self.diagonal and common & self.middle[0]

        flags = (1 << (self.k+1)) - 1
        layer = {(0, 0)}
        for w in range(1, length+1):
            layer = {(v, f | g) for u, f in layer for v, g in self.mark[w % 2][u]}
        assert (0, flags) in layer
        return common

    def minimal(self, reverse):
        """Generate by inclusion pruning. The returned families are rechecked."""
        family = [dict() for _ in range(10)]
        pending = deque()

        def add(i, mask):
            assert mask and mask & ~self.atoms[i] == 0
            active = family[i]
            z = mask.bit_count()
            if mask in active or any(k < z and v & mask == v for v, k in active.items()):
                return
            for v in [v for v, k in active.items() if z < k and v & mask == mask]:
                del active[v]
            active[mask] = z
            pending.append((i, mask))

        add(0, self.atoms[0])
        if reverse:
            for i in range(1, 10):
                add(i, self.atoms[i])
        while pending:
            i, mask = pending.popleft()
            if mask not in family[i]:
                continue
            if reverse:
                pre = self.bw[i](mask)
            for j in range(10-i):
                add(j, pre & self.atoms[j] if reverse else self.fw[j](mask))
        return family

    def check_closure(self, past, future, common):
        """Check witnesses without relying on the order or pruning in minimal."""
        def contains(mask, family):
            if mask in family:
                return True
            return any(mask & member == member for member in family)

        counts = sum(map(len, past)), sum(map(len, future))
        assert counts == {3: (165, 1060), 4: (3227, 20969)}[self.k]
        assert contains(common, past[0])
        for i in range(10):
            assert past[i] and future[i]
            for mask in past[i]:
                assert mask and mask & ~self.atoms[i] == 0
                assert all(mask & other for other in future[i])
                if i < 5:
                    assert mask & self.diagonal
                for j in range(10-i):
                    assert contains(self.fw[j](mask), past[j])
            for mask in future[i]:
                assert mask and mask & ~self.atoms[i] == 0
                pre = self.bw[i](mask)
                for j in range(10-i):
                    assert contains(pre & self.atoms[j], future[j])
        print(f"a = {self.k}   verified reset, marks, closure and intersections for {counts}")


def times(row):
    """Multiply a row by the symmetric ten-phase matrix M."""
    return [sum(row[:10-i]) for i in range(10)]


def bounds(lower, upper, total):
    for _ in range(40):
        lower, upper, total = times(lower), times(upper), times(total)
    assert all(0 <= x <= y <= z and z > 0 for x, y, z in zip(lower, upper, total))
    return (min(Fraction(x, z) for x, z in zip(lower, total)),
            max(Fraction(y, z) for y, z in zip(upper, total)))


def boundary(model, cover, reverse):
    """Propagate the uncertain prefixes or suffixes exactly for 24 edges."""
    # For each atom, index the members of the local family that contain it.
    blocks = []
    for family in cover:
        hit = [0]*model.n
        for k, member in enumerate(family):
            for t in bits(member):
                hit[t] |= 1 << k
        blocks.append(((1 << len(family))-1, hit))

    def hits_all(i, mask):
        missing, hit = blocks[i]
        for t in bits(mask):
            missing &= ~hit[t]
            if not missing:
                return True
        return False

    total = [0]*10
    certain = [0]*10
    pending = Counter()

    def classify(i, mask, count):
        if mask:
            if hits_all(i, mask):
                certain[i] += count
            else:
                pending[i, mask] += count

    if reverse:
        # Even target, odd seed. For odd targets the suffix factor is 1.
        for i in range(10):
            for offset in range(10-i):
                total[i] += 1
                classify(i, model.atoms[i] & model.middle[offset], 1)
    else:
        for x in range(1, 10):
            for i in range(10-x):
                total[i] += 1
                classify(i, model.fw[i](model.first[x]), 1)

    for _ in range(24):
        total, certain = times(total), times(certain)
        previous, pending = pending, Counter()
        for (i, mask), count in previous.items():
            if reverse:
                pre = model.bw[i](mask)
            for j in range(10-i):
                target = pre & model.atoms[j] if reverse else model.fw[j](mask)
                classify(j, target, count)
    possible = certain[:]
    for (i, _), count in pending.items():
        possible[i] += count
    return bounds(certain, possible, total), sum(pending.values())


def check():
    floors = {3: (9996681910886829, 9996802406603350),
              4: (1545573967081153, 1545592748302914)}
    results = {}
    for a in (3, 4):
        model = Model(a)
        common = model.reset()
        past = model.minimal(False)
        future = model.minimal(True)
        model.check_closure(past, future, common)
        p, left = boundary(model, future, False)
        q, right = boundary(model, past, True)
        assert (left, right) == {3: (142, 847), 4: (9621, 95946)}[a]
        results[a, 1] = p
        results[a, 0] = (p[0]*q[0], p[1]*q[1])
        for r in (0, 1):
            lo, hi = results[a, r]
            scale = 10**16
            n = floors[a][r]
            assert n < lo * scale <= hi * scale < n+1
            print(f"  0.{n} < d({a+2},{r}) / beta_{r} < 0.{n+1}")
    for r, digits in enumerate((154608697251, 154608712410)):
        p, q = results[3, r], results[4, r]
        assert Fraction("0.154608") < q[0] / p[1] <= q[1] / p[0] < Fraction("0.154609")
        assert Fraction(digits, 10**12) < q[0] / p[1] <= q[1] / p[0] < Fraction(digits+1, 10**12)
        print(f"0.{digits} < tau_{r} < 0.{digits+1}")


if __name__ == "__main__":
    check()
