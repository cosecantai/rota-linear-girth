"""Reproducible component checks for refreshing-columns.md.

Small fixtures test the rank and adaptive-exposure arguments, independently
of the very large sufficient numerical thresholds in the theorem.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, floor, isqrt, log
from random import Random

rng = Random(427101)
stats = Counter()


def bounds(n, k):
    w = log(n)
    a = n * min(1, w / k) / 10**7
    b = s = floor(a / 1000)
    L = 12 + ceil(4 * w / log(w))
    assert n >= 10**20 and n >= 10**15 * k * k
    assert a >= 0.9999999 * 10**8 * k * w and a * a >= 400 * n * w
    assert b >= a / 1100 and L <= 2 * w
    assert n * n // (8 * k) > 306 * k * n and n >= 4 * k
    assert 3 * k + 1 <= 1000 * a
    assert n - 3 * k - 1 >= 0.99 * n and n // 100 + 1 <= 0.02 * n
    assert 0.5 * n**0.84 > 1
    assert k + s <= 0.002 * a
    assert log(2 * n) / (9000 * a / n) <= n
    assert log(4 * w) + 2 * w - 900 * a < log(0.25)
    assert n * (log(2) + log(n * n + 1)) - 27000 * a * b < log(0.25)
    x = 9000 * a / n
    while x <= log(2 * n):
        assert (log(2) + 3 + x) * (
            k + s
        ) - 0.9 * n * x + 60 * a + 0.66 * n * x <= -0.1 * n * x
        x *= 2
    u = n // (3 * (k + 2))
    assert 3 * k <= u and 10 * k * (u - 3 * k) >= n
    assert b + L + 1 + k + 1 < a
    assert k * n < 0.1 * a * a * n / (20 * k)
    assert k * n < 0.01 * (a / 2) * n * a
    assert a / (8 * k) > w**0.5
    assert ceil(3 * w / log(w)) + 4 <= L
    assert b + 4 * k + 1 + (k + 1) * (L + 1) < 0.01 * a
    assert 6 * k / n + 16 * k / a < 0.1
    assert w + b * log(4 * 2.72 * 0.02 / 0.9) < 0
    assert L + 1 <= b and s / 4 + 2 + k <= s - 2
    assert s >= 96 * L * k and 6 * 16 * L * n * k / s + b + L + 1 < 0.1 * n
    stats["parameter tuples"] += 1


def span(S):
    A = {0}
    for x in S:
        if x not in A:
            A.update([x ^ y for y in A])
    return frozenset(A)


def binary_choices():
    # Rational surrogate e^{-t}=1/13. Sum over all outcomes of the
    # adaptive process, then separately test that the witness's choices
    # need only k+s bits and are predictable once the string is fixed.
    for case in range(20):
        pools = [
            [rng.randrange(16) for _ in range(rng.randrange(2, 4))] for _ in range(5)
        ]
        S0 = span([1, 2])
        k, s = 2, 1
        K = span([1, 2, rng.randrange(16)])
        prob = F(1)
        for pool in pools:
            prob /= len(pool)
        alpha = F(1, 13)
        for bits in product([0, 1], repeat=k + s):
            total = 0
            for outcomes in product(*pools):
                S = S0
                den = 1
                misses = 0
                for x, pool in zip(outcomes, pools):
                    v = F(sum(y in S for y in pool), len(pool))
                    den *= v + (1 - v) * alpha
                    if x not in S:
                        if misses < len(bits) and bits[misses]:
                            S = span([*S, x])
                        misses += 1
                total += prob * alpha**misses / den
            assert total == 1
            stats["conditional expectation identities"] += 1
        for draws in product(*pools):
            if sum(x not in K for x in draws) > s:
                continue
            S = S0
            bits = []
            for x in draws:
                if x not in S:
                    bits.append(x in K)
                    if x in K:
                        S = span([*S, x])
            assert sum(bits) <= k and len(bits) <= k + s and S <= K
            stats["witness strings"] += 1


def fixture(n, dimension, repeated):
    # For distinct labels, generic independent coordinates of dimension
    # n-dimension underneath a fixed binary projection. Generic over a
    # rational function extension of F_2. Add parallel copies afterward.
    k = dimension + repeated
    value = {}
    source = []
    for i in range(n):
        row = []
        for j in range(n):
            label = (0, j) if i == 1 and j < repeated else (i, j)
            value[label] = (1 << j) if j < dimension else 0
            row.append(label)
        rng.shuffle(row)
        source.append(row)

    def rank(S):
        labels = set(S)
        return min(
            len(labels),
            n - dimension + len(span(value[x] for x in labels)).bit_length() - 1,
        )

    assert all(rank(row) == n for row in source)
    grid = [list(c) for c in zip(*source)]
    pinned = [set(rng.sample(range(n), rng.randrange(0, 3))) for C in grid]

    def minus(C, I):
        return [x for i, x in enumerate(C) if i not in I]

    def contains(B, x):
        return rank([*B, x]) == rank(B)

    arrivals = defaultdict(dict)
    for col, C in enumerate(grid):
        start_rank = rank(C)
        assert start_rank >= n - k
        S = [C[i] for i in pinned[col]]
        if rank(S) < len(S):
            pinned[col] = set()

    # The same destination may be reached by many alternative walks.
    def step(path, actual, depth):
        p = path[-1]
        r = rank(actual)
        for i, x in enumerate(actual):
            if i in pinned[p] or x != grid[p][i] or rank(minus(actual, {i})) < r:
                continue
            for c, B in enumerate(grid):
                if c in path or i in pinned[c]:
                    continue
                y = B[i]
                if contains(actual, y):
                    continue
                Y = minus(B, {i})
                if rank(Y + [x]) == rank(B) - 1:
                    assert rank(Y) == rank(B) - 1 and contains(Y, x)
                    supp = set(range(n)) - {i}
                    for j in sorted(supp):
                        if contains([B[t] for t in supp - {j}], x):
                            supp.remove(j)
                    assert supp
                    for j in supp:
                        assert rank(minus(B, {i, j}) + [x]) == rank(Y)
                    arrivals[c][p, i] = supp
                    stats["losing transfers"] += 1
                    if depth > 1:
                        new = B.copy()
                        new[i] = x
                        step(path + [c], new, depth - 1)
                else:
                    assert rank(Y + [x]) >= rank(B)
                    stats["terminal transfers"] += 1

    for c, C in enumerate(grid):
        if rank(C) < n:
            step([c], C, 3)
    for c, group in arrivals.items():
        if len(group) > k:
            assert len(set.union(*group.values())) >= n - k
            stats["support unions"] += 1
        rows = {i for p, i in group}
        for I in combinations(sorted(rows), k + 1):
            base = minus(grid[c], set(I))
            extra = 0
            for p, B in enumerate(grid):
                for i, x in enumerate(B):
                    if p == c and i not in I:
                        continue
                    assert contains(base, x) == all(
                        contains(minus(grid[c], {j}), x) for j in I
                    )
                    extra += contains(base, x)
            assert extra <= k
            stats["closure intersections"] += 1
    stats["test grids"] += 1


def transversal(n):
    # One basis of units. All labels in column i outside this basis
    # have generic support [n] minus i (a transversal matroid). Thus
    # every n-set has rank >= n-1. Test the simultaneous alternative
    # arrivals at the basis and the intersections for k=1.
    coords = set(range(n))
    B = [frozenset({i}) for i in range(n)]
    donors = [[frozenset(coords - {i}) for j in range(n)] for i in range(n - 1)]

    def rank(C):
        match = {}

        def assign(i, visited):
            for j in sorted(C[i]):
                if j in visited:
                    continue
                visited.add(j)
                if j not in match or assign(match[j], visited):
                    match[j] = i
                    return True
            return False

        return sum(assign(i, set()) for i in range(len(C)))

    H = {}
    assert rank(B) == n
    for row in zip(B, *donors):
        assert rank(row) == n
    for i, C in enumerate(donors):
        D = C.copy()
        D[i] = B[i]
        V = B.copy()
        V[i] = C[i]
        assert (rank(C), rank(D), rank(V)) == (n - 1, n, n - 1)
        H[i] = [x for j, x in enumerate(B) if i != j]
        for j in range(n):
            assert rank([x for t, x in enumerate(V) if t != j]) == n - 1
        stats["simultaneous arrival rows"] += 1
    for i, j in combinations(H, 2):
        G = [x for t, x in enumerate(B) if t not in (i, j)]
        extra = 0
        for x in [*B, *[C[0] for C in donors]]:
            test = rank(G + [x]) == n - 2
            assert test == (rank(H[i] + [x]) == n - 1 and rank(H[j] + [x]) == n - 1)
            if x not in G:
                extra += test
        assert extra == 0
        stats["closure intersections"] += 1


if __name__ == "__main__":
    for n in range(5, 17):
        transversal(n)
    for power in range(20, 125):
        n = 10**power
        limit = isqrt(n // 10**15)
        for k in sorted(
            {
                1,
                2,
                int(log(n)),
                ceil(log(n)),
                limit,
                limit - 1,
                *[rng.randint(1, limit) for i in range(10)],
            }
        ):
            bounds(n, k)
    binary_choices()
    for n in [6, 7, 8, 9, 10]:
        for dimension in range(1, 4):
            for repeated in [0, 1]:
                for rep in range(8):
                    fixture(n, dimension, repeated)
    print(dict(stats))
