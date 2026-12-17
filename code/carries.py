"""One-pair rules and nonnegative matrix operations, shared by the checks."""


def bits(mask):
    """The elements of a set encoded by an integer bit mask."""
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def column(raw, a, e, b=10):
    """Yield the two output digits (low first) and next two carry bits."""
    low, left = divmod(raw + a, b)
    for u in (0, 1):
        high, right = divmod(raw + u, b)
        if high == e:
            yield left, right, low, u


def neutral(raw, cut, k, b=10):
    """Pass raw through k layers N. The first pair 2a+e is least significant.

    Each result is (emission, new cut, mask of layers with raw input >= b).
    The final carry-free addition, if any, is left to the caller.
    """
    if k == 0:
        yield raw, 0, 0
        return
    a, e = divmod(cut % 4, 2)
    for left, right, low, u in column(raw, a, e, b):
        for r, h, flags in neutral(left + right, cut // 4, k - 1, b):
            yield r, 4*h + 2*low + u, 2*flags + int(raw >= b)


def same_atoms(b, k):
    """Transitions for k layers N followed by a carry-free addition."""
    matrix = [[0] * b for _ in range(4**k)]
    for cut, row in enumerate(matrix):
        for raw in range(2*b - 1):
            for d, j, _ in neutral(raw, cut, k, b):
                if d < b:
                    row[d] |= 1 << j
    return matrix


def same_image(matrix, mask):
    """One deterministic successor set for each digit."""
    row = [0] * len(matrix[0])
    for i in bits(mask):
        row = [s | t for s, t in zip(row, matrix[i])]
    return row


def multiply(rows, vector):
    """Matrix times column. Repeated indices in a row count parallel edges."""
    get = vector.__getitem__
    return [sum(map(get, row)) for row in rows]


def power(rows, exponent, vector=None):
    if vector is None:
        vector = [1] * len(rows)
    for _ in range(exponent):
        vector = multiply(rows, vector)
    return vector


def dot(a, b):
    assert len(a) == len(b)
    return sum(x*y for x, y in zip(a, b))
