"""Check one finite instance directly. Run with Python 3.10 or later."""
import sys


def require(test, reason):
    if not test:
        raise ValueError(reason)


from itertools import combinations, islice, product
from math import comb


def check(q):
    require(q >= 2, "expected q >= 2")
    k = 4
    while comb(k - 1, k // 2 - 1) < q:
        k += 1
    supports = [frozenset((0, *s)) for s in islice(
        combinations(range(1, k), k // 2 - 1), q)]
    binary = [tuple(int(i in col) for col in supports) for i in range(k)]
    require(len(set(binary)) == k, "duplicate binary rows")
    # For any target not covered by a constant row, each of the
    # q-2 other letters occurs at most once. Two binary entries remain.
    all_pairs = set(product(range(2), repeat=2))
    for i, j in combinations(range(q), 2):
        require({(row[i], row[j]) for row in binary} == all_pairs, (i, j))
    if q <= 6:
        code = binary + [(x,) * q for x in range(2, q)]
        for x in product(range(q), repeat=q):
            require(any(sum(a == b for a, b in zip(x, row)) >= 2 for row in code), x)
    print(f"PASS q={q}, {q-2+k} rows, {comb(q, 2)} complete binary column pairs")


if __name__ == "__main__":
    for value in sys.argv[1:] or [2, 5, 6, 91]:
        check(int(value))
