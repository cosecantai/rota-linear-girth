"""Finite local checks for restarting-repairs.md. Run with python3.

Take a direct sum of a binary rank-t matroid and the rank-4 Vamos matroid.
Blanks are loops in that sum. Lift by n-k free coordinates (matroid union
with a uniform matroid). On a set S of occurrences the rank is exactly
min(len(S), n-k+toprank(S)). Contracting n-k blanks and restricting to one
copy of each Vamos point recovers Vamos. Store only the nonblank positions.
"""

from collections import Counter
from random import Random


stats = Counter()


def ceildiv(a, b):
    return -(-a // b)


def depth(h, H):
    d = 0
    while h < H:
        h *= 16
        d += 1
    return d


def T(p):
    return 6 * 4**p - 2


def check_inequalities():
    K = set(range(1, 400))
    for r in list(range(1, 20)) + [36, 64, 129]:
        for shift in [-2, -1, 0, 1, 2]:
            K.add(16**r // 2 + shift)
    for k in sorted(K):
        H = 2 * k
        for n in [512 * k, 512 * k + 1, 763 * k, 10**16 * k]:
            assert (n // 2 - 81 * k) * 3 > n
            assert 20 * n > 60 * 70 * H + n * 3
            assert n * n // 20 > (4 * k + 1) * n
            assert n - 6 * k >= 2 * k + 2
            assert (n - 8 * k) * (n - 5 * k + 1) > (2 * k - 1) * n
            for p in range(depth(1, H) + 1):
                pp = (p - 1) // 2 if p else 0
                v = ceildiv(H, 16**pp)
                assert depth(v, H) <= pp
                L0 = 2 * T(pp) + 1 if p else 4
                Tp = T(p)
                assert 2**p * (L0 + 1) - 1 <= Tp
                assert Tp <= 12 * H and Tp * v <= 120 * H
                assert 6 * Tp <= n and 31 * n >= 12 * Tp * v
                assert 4 * 12 * Tp < 3 * (n - H - 2)
                if p >= 2:
                    U = ceildiv(H, 16 ** (p - 1)) - 1
                    assert U + p + 1 <= v
                for j in range(p + 1):
                    L = 2**j * (L0 + 1) - 1
                    assert L <= Tp
                    low = ceildiv(H, 16**j)
                    high = ceildiv(H, 16 ** (j - 1)) - 1 if j else H
                    for h in {low, high, (low + high) // 2}:
                        assert depth(h, H) == j
                        if h < H:
                            available = 80 * n * h if h <= k else n * n // 3 - n
                            assert available - (3 * h + 1) * n >= 64 * n * h
                            m = min(16 * h, H)
                            assert depth(m, H) == j - 1 and m >= h + 1
                            assert m == H or 2 * h + m <= 2 * m
                            b = (L - 1) // 2
                            assert 3 * Tp - L + 1 + b == 3 * Tp - b
                            assert 32 * h >= 2 * m
                        else:
                            assert 70 * n * H - (H + 1) * n >= 64 * n * H
                        stats["induction cases"] += 1


# Top codes 1,2,... are binary vectors, -1,...,-8 are Vamos elements.
pairs = [{-i, -i - 1} for i in (1, 3, 5, 7)]
nonbases = {
    frozenset(pairs[i] | pairs[j])
    for i in range(4)
    for j in range(i + 1, 4)
    if (i, j) != (2, 3)
}


def rk(points):
    binary = {}
    v = set()
    for x in points:
        if x < 0:
            v.add(x)
            continue
        while x and x.bit_length() in binary:
            x ^= binary[x.bit_length()]
        if x:
            binary[x.bit_length()] = x
    return len(binary) + min(4, len(v)) - int(frozenset(v) in nonbases)


def check_grid(t, seed):
    rng = Random(seed)
    k = t + 4
    n = 512 * k

    def unit(i):
        return 1 << i

    binary = [unit(i) for i in range(t)]
    v0 = [-1, -3, -5, -7]
    standard = binary + v0
    X, Y, Z = 0, 1, 3 * k
    # Ordinary columns j have the standard basis in rows j through j+k-1.
    # At X and Y substitute two special columns. Restore any disturbed input
    # rows by extra entries in two distant columns.
    grid = {}
    rows = {}

    def setcell(c, r, z):
        assert r not in grid.setdefault(c, {})
        if z:
            grid[c][r] = z
            rows.setdefault(r, []).append(z)

    def default(c):
        return {(i + c) % n: z for i, z in enumerate(standard)}

    for c in (X, Y):
        for r, z in default(c).items():
            setcell(n // 2 + c, r, z)
    for i in range(1, t):
        setcell(X, i, unit(1 + i % (t - 1)))
        setcell(Y, i, 1 ^ unit(i))
    setcell(Y, 0, 1)
    for i, v in enumerate(v0):
        setcell(X, t + i, v)
        setcell(Y, t + i, v)
    for r, v in enumerate([-2, -4, -6, -8], start=5 * k):
        setcell(Z, r, v)
    # One copy of every coordinate in a second block of Z. After using
    # one copy to restore Y we will use the changed Z to restore X.
    extra = list(range(6 * k, 7 * k))
    rng.shuffle(extra)
    for i, r in enumerate(extra):
        setcell(Z, r, standard[i])
    # Sparse row check by aggregating only the affected rows. All other
    # rows still contain their initial cyclic basis.
    for r, added in rows.items():
        top = [z for i, z in enumerate(standard) if (r - i) % n not in (X, Y)]
        assert rk(top + added) == k
    for c, D in grid.items():
        if c not in (X, Y):
            assert D.keys().isdisjoint(default(c))
            D.update(default(c))
        assert rk(D.values()) == k - int(c == X)
    # Every column is an n-set. Omitting zeros just suppresses its loops
    # in the top matroid. The following checks always use top ranks.
    assert len(set(x for D in grid.values() for x in D.values() if x < 0)) == 8
    assert rk([*binary, -5, -6, -7, -8]) == k
    assert rk([*binary, -1, -2, -7, -8]) == k - 1
    stats["grids"] += 1
    stats["rows"] += n

    def swap(A, B, i):
        A = A.copy()
        B = B.copy()
        A[i], B[i] = B.get(i, 0), A.get(i, 0)
        return A, B

    def test_witness(D, missing, vals):
        assert rk(D.values()) == k - 1
        for i, val in vals.items():
            assert rk([*D.values(), val]) == k - 1 + int(i == missing)
            stats["ordered incidences"] += 1

    for i in range(1, t):
        xa, ya = swap(grid[X], grid[Y], i)
        assert rk([*grid[X].values(), grid[Y][i]]) == k
        test_witness(xa, i, grid[X])
        test_witness(ya, i, grid[Y])
        stats["two defects"] += 1
        # X is forbidden throughout the repair at Y.
        yb, za = swap(ya, grid[Z], extra[i])
        assert rk(yb.values()) == rk(za.values()) == k
        # Reset the reference to the actual grid, including changed Z.
        j = 1 + i % (t - 1)
        xb, zb = swap(xa, za, extra[j])
        assert rk(xb.values()) == rk(zb.values()) == k
        for r in [i, extra[i], extra[j]]:
            assert sorted([xb.get(r, 0), yb.get(r, 0), zb.get(r, 0)]) == sorted(
                grid[c].get(r, 0) for c in (X, Y, Z)
            )
        stats["repairs reusing Z"] += 1
    # Active case, first row.
    xa, ya = swap(grid[X], grid[Y], 0)
    assert rk(xa.values()) == k and rk(ya.values()) == k - 1
    yb, za = swap(ya, grid[Z], extra[0])
    assert rk(yb.values()) == rk(za.values()) == k
    stats["active transfers"] += 1


if __name__ == "__main__":
    check_inequalities()
    for t in [4, 5, 8, 16, 17, 23, 32, 33, 49, 65, 80]:
        for seed in range(4):
            check_grid(t, seed)
    print(dict(stats))
