"""The decimal two-step matrix and bounds for its Perron root."""
from fractions import Fraction
from itertools import product

from carries import column, same_atoms, same_image


ROOT = (Fraction("9.93720750784"), Fraction("9.93720750785"))


def transfer_data(rows):
    states = range(1, 16)
    matrix = [[0] * 15 for _ in states]
    for s in states:
        for digit in range(10):
            t = same_image(rows, s)[digit]
            if t:
                matrix[s - 1][t - 1] += 1

    leading = [0] * 15
    by_digit = [0] * 10
    for raw in range(1, 19):
        for low, high, a, e in column(raw, 0, 0):
            if 0 < low + high < 10:
                by_digit[low + high] |= 1 << (2 * a + e)
    for mask in by_digit:
        if mask:
            leading[mask - 1] += 1

    even = [int(bool(s & 9)) for s in states]  # 00 or 11 meets at an even center
    odd = []
    for s in states:
        possible = set()
        for a, e in product(range(2), repeat=2):
            if s & (1 << (2 * a + e)):
                for d in range(10):
                    carry, middle = divmod(2 * d + a, 10)
                    if carry == e and 2 * middle < 10:
                        possible.add(2 * middle)
        odd.append(len(possible))
    return matrix, leading, (even, odd)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def multiply(matrix, vector):
    return [dot(row, vector) for row in matrix]


def check_rate(matrix):
    assert sum(map(sum, matrix)) == 149
    v = [1] * 15
    for _ in range(1700):
        v = [x + y for x, y in zip(v, multiply(matrix, v))]
    ratios = [Fraction(x, y) for x, y in zip(multiply(matrix, v), v)]
    assert ROOT[0] < min(ratios) <= max(ratios) < ROOT[1]
    print("Two-step rate verified: 9.93720750784 < lambda < 9.93720750785.")


def count_nn(h):
    matrix, leading, (v, _) = transfer_data(same_atoms(10, 1))
    for _ in range(h-1):
        v = multiply(matrix, v)
    return dot(leading, v)


def check():
    check_rate(transfer_data(same_atoms(10, 1))[0])


if __name__ == "__main__":
    check()
