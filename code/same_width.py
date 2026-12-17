"""Same-width graphs, the third rate, and the 43,744-set lower test for the fourth."""
from collections import deque
from itertools import combinations

from carries import bits, multiply, power, same_atoms, same_image


def reachable(atoms):
    """Determinize from the zero singleton, omitting the empty set."""
    queue = deque([1])
    indices = {1: 0}
    rows = []
    while queue:
        row = []
        for mask in same_image(atoms, queue.popleft()):
            if mask:
                if mask not in indices:
                    indices[mask] = len(indices)
                    queue.append(mask)
                row.append(indices[mask])
        rows.append(row)
    return rows, indices


def max_distance(rows):
    queue = deque([0])
    distance = {0: 0}
    while queue:
        i = queue.popleft()
        for j in rows[i]:
            if j not in distance:
                queue.append(j)
                distance[j] = distance[i]+1
    assert len(rows) == len(distance)
    return max(distance.values())


def check_two():
    for b in range(3, 13):
        atoms = same_atoms(b, 1)
        for digit in range(b):
            if digit == 0:
                expected = [1, 4, 0, 8]
            elif digit % 2 == 0:
                expected = [1, 4, 2, 8]
            else:
                expected = [2, 8, 1, 4]
            if digit == b-1:
                expected[1] |= 2
                expected[2] |= 4
            assert expected == [row[digit] for row in atoms]
        rows, indices = reachable(atoms)
        reverse = [[] for _ in rows]
        for mask, i in indices.items():
            assert len(rows[i]) == b - int(mask == 4)
            assert rows[i].count(indices[4]) <= b//2
            for j in rows[i]:
                reverse[j].append(i)
        assert 0 in rows[0] and indices[4] not in rows[indices[4]]
        assert (max_distance(rows), max_distance(reverse)) == ((3, 3) if b % 2 else (6, 4))
        if b % 2:
            assert set(indices) == {1, 2, 4, 8, 6, 9}
        else:
            assert len(indices) == 15
        state = 1
        for d in map(int, "0020101"):
            state = same_image(atoms, state)[d]
        assert state == 1
    print("One-layer table, distances, missing edges and the seven-letter loop verified.")


def check_carry_rules():
    """Compare the affine carry formulas with literal columns in base ten."""
    b = 10
    for m in (2, 3):
        q = 2**m

        def decode(t):
            low = high = 0
            for _ in range(m):
                low, high = 2*low + (t//2) % 2, 2*high + t % 2
                t //= 4
            return low, high

        decoded = [decode(t) for t in range(q*q)]
        atoms = same_atoms(b, m)
        assert atoms[0][q] == 1
        for (a, e), row in zip(decoded, atoms):
            for d, mask in enumerate(row):
                dest = {decoded[j] for j in bits(mask)}
                ordinary = (e, (d-a+2*b*e) % q)
                if d == q-2 and (a, e) == (q-1, 0):
                    assert not dest
                elif q-2 <= d < b-1:
                    assert dest == {ordinary}
                elif d == b-1:
                    assert ordinary in dest
                    if a % 2 == 0 and e % 2 == 1:
                        assert ((e-1) % q, (ordinary[1]-b) % q) in dest
    print("Affine carry rules, the deletion and the extra edge checked for m = 2 and 3.")


def check_three():
    atoms = same_atoms(10, 2)
    rows, indices = reachable(atoms)
    assert len(indices) == 65535
    assert 0 in rows[0]
    mask = 1
    for digit in map(int, "00402020101"):
        mask = same_image(atoms, mask)[digit]
    assert mask == 1
    v = [10**15]*len(rows)
    for _ in range(400):
        v = [x // 10 for x in multiply(rows, v)]
    assert min(v) > 0
    assert all(988074100*y < 10**8*x < 988074104*y
               for x, y in zip(multiply(rows, v), v))
    print("Third-generation graph and 9.88074100 < mu < 9.88074104 verified.")


def check_four():
    atoms = same_atoms(10, 3)
    sets = [sum(1 << j for j in c)
            for k in range(1, 4) for c in combinations(range(64), k)]
    assert len(sets) == 43744
    index = {mask: i for i, mask in enumerate(sets, 1)}
    index[0] = 0

    # Store only edges where a choice between triples is needed separately.
    rows = [[]]
    choices = {}
    for i, mask in enumerate(sets, 1):
        row = []
        for d, image in enumerate(same_image(atoms, mask)):
            if image in index:
                row.append(index[image])
            else:
                choices[i, d] = tuple(index[sum(1 << j for j in c)]
                                      for c in combinations(bits(image), 3))
                row.append(0)
        rows.append(row)
    v = [0] + [1]*len(sets)
    for step in range(40):
        for (i, d), options in choices.items():
            rows[i][d] = max(options, key=v.__getitem__)
        w = multiply(rows, v)
        if step == 39:
            assert all(100*x > 963*y > 0 for x, y in zip(w[1:], v[1:]))
        v = w
    print("Fourth-generation lower bound nu > 9.63 verified on 43,744 sets.")


def check():
    check_two()
    check_carry_rules()
    check_three()
    check_four()


if __name__ == "__main__":
    check()
