"""Local tests for concentrated-rows.md. Use python3 -B and enable assertions.
The small grids scale down reserves and do not model the asymptotic constants.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

from check_cell_caps import pack
from check_original_walks import rank, basis
from check_vacancy_flag import vr, vbases, sub

rng = Random(731021)
totals = Counter()


def check_pair(J, A, V, n, R, m, e):
    delta = R(J) - R(J & A)
    d = R(J | A) - R(A)
    correction = delta - d
    assert correction >= 0
    # For the union on the left, e is computed on its closure.
    assert e(J & A) + e(J | A) + m * correction <= e(J) + e(A)
    gain = lambda Z: R(Z | V) - R(Z)
    assert gain(J & A) + gain(J | A) <= gain(J) + gain(A) + correction
    totals["pairs"] += 1
    totals["positive correction"] += correction > 0
    totals["correction needed for gain"] += gain(J & A) > gain(J) + gain(A)
    return correction


def intersections():
    def lattice(E, R, rows):
        @lru_cache(None)
        def cl(T):
            return frozenset(x for x in E if R(T | {x}) == R(T))

        n = R(E)
        m = len(rows)

        @lru_cache(None)
        def e(T):
            result = sum(R(T) - len(C & cl(T)) for C in rows)
            assert result >= 0
            return result

        return cl, e

    E = frozenset(range(8))
    cl, e = lattice(E, vr, vbases)
    flats = [S for S in sub if cl(S) == S]
    for J, A in product(flats, repeat=2):
        for V in sub:
            if len(V) == 2:
                check_pair(J, A, V, 4, vr, len(vbases), e)
    totals["Vamos flats"] = len(flats)
    for n in range(5, 12):
        rows = [frozenset(basis(n, rng)) for _ in range(n - 2)]
        E = frozenset.union(*rows)
        R = lru_cache(50000)(rank)
        cl, e = lattice(E, R, rows)
        for _ in range(300):
            J = E
            V = frozenset(rng.sample(sorted(E), 2))
            dsum = gap = gbound = ebound = 0
            for i in range(1, n + 1):
                A = cl(frozenset(rng.sample(sorted(E), rng.randrange(n - 3, n + 1))))
                gap += check_pair(J, A, V, n, R, len(rows), e)
                dsum += R(A | J) - R(A)
                gbound += R(A | V) - R(A)
                ebound += e(A)
                J = J & A
                assert gap == n - R(J) - dsum
                assert e(J) + len(rows) * gap <= ebound
                assert R(J | V) - R(J) <= gbound + gap
                if not J:
                    break
            totals["chains"] += 1


def forest(T, rows, R, n):
    """Start greedy. Then use actual independent vacancy moves with fixed T."""
    G = list(T)
    unused = set().union(*rows)
    all_regular = sorted(unused)
    rng.shuffle(all_regular)
    for x in all_regular:
        for j, col in enumerate(G):
            if len(col) < n and R(col | {x}) > len(col):
                G[j] |= {x}
                unused.remove(x)
                break
    while unused:
        roots = [j for j in range(n) if len(G[j]) < n]
        todo = [(j, G, ()) for j in roots]
        seen = set()
        home = {x: j for j in range(n) for x in G[j] - T[j]}
        answer = None
        witnesses = [[] for j in G]
        for j, P, path in todo:
            totals["visits"] += 1
            totals["returns"] += j in path
            B = P[j]
            witnesses[j].append(B)
            assert T[j] <= B and R(B) == len(B) < n
            for x in all_regular:
                if x in seen or x in B or R(B | {x}) <= len(B):
                    continue
                Q = P.copy()
                Q[j] = B | {x}
                if x in unused:
                    answer = Q
                    unused.remove(x)
                    break
                k = home[x]
                assert x in Q[k] - T[k] and k != j
                Q[k] -= {x}
                todo.append((k, Q, path + (j,)))
                seen.add(x)
            if answer is not None:
                break
        if answer is not None:
            totals["augmentations"] += 1
            G = answer
        else:
            U = [C - seen for C in rows]
            W = [C - seen for C in G]
            assert sum(map(len, U)) == len(unused) + sum(
                len(B - A) for A, B in zip(T, W)
            )
            union = frozenset().union(*U)
            for j, B in enumerate(W):
                assert all(B <= X for X in witnesses[j])
                assert R(B | union) == R(B)
                assert len(B) + len(witnesses[j]) + max(n - len(G[j]) - 1, 0) == n
            totals["failed forests"] += 1
            return U, W
    assert all(T[j] <= G[j] and R(G[j]) == len(G[j]) == n for j in range(n))
    totals["completed forests"] += 1
    return None, G


def concentrated(n, t, q):
    # The simplified matroid has a free budget of n-q plus one per represented
    # special direction. Regular rows are copies. All labels in the exceptional
    # rows are private, with the q special directions initially colliding.
    m = n - t
    E = frozenset(range(n * n))
    rows = [frozenset(range(i * n, (i + 1) * n)) for i in range(n)]
    reg = rows[t:]

    def label(x):
        return x if x < t * n else t * n + x % n

    def dirs(X):
        return frozenset(x % n for x in X if x % n < q)

    @lru_cache(180000)
    def R(X):
        return min(len(set(map(label, X))), n - q + len(dirs(X)))

    def closure(X):
        return frozenset(x for x in E if R(X | {x}) == R(X))

    def e(X):
        return sum(R(X) - len(B & closure(X)) for B in reg)

    assert all(R(B) == n for B in rows)
    b = (3 * q + t - 1) // t
    c = t * b
    C = range(c)
    ordinary = range(c, n)
    assert c + q < n
    pos = list(range(c, n)) + list(C)
    initial = [frozenset(i * n + pos.index(j) for i in range(t)) for j in range(n)]
    U, W = forest(initial, reg, R, n)
    assert U is not None
    B = min((W[j] for j in ordinary), key=len)
    s = len(B)
    L = sum(len(W[j]) - s for j in ordinary)
    D = sum(max(0, s - len(X)) for X in U)
    assert 2 * sum(max(0, len(X) - s) for X in U) <= L
    assert L + 2 * D + 2 * sum(len(W[j]) - s for j in C) < 2 * t * (n - s)
    for j in range(n):
        assert n * (R(B | W[j]) - len(W[j])) <= 2 * D
    A = closure(B.union(*U))
    d = n - R(A)
    assert q == d and R(A) - s <= 12 * t * d / n
    assert e(A) <= 50 * t * d
    assert sum(R(A | initial[j]) - R(A) for j in ordinary) <= 20 * t * d
    # Select the projection basis and distribute by the capacity argument.
    picks = [set(x for x in row if x not in A) for row in rows[:t]]
    selected = set().union(*picks)
    bases = pack(d, t, lambda X: R(A | X) - R(A), picks, b)
    T = [set() if j in C else set(initial[j] - selected) for j in range(n)]
    for h, H in enumerate(bases):
        for row in picks:
            for idx, x in enumerate(sorted(H & row)):
                T[h * b + idx].add(x)
        assert R(A.union(*T[h * b : h * b + b])) == n
    for i, row in enumerate(rows[:t]):
        missing = list(row - set().union(*T))
        rng.shuffle(missing)
        for col in T:
            if not col & row:
                col.add(missing.pop())
        assert not missing
    T = list(map(frozenset, T))
    assert all(len(X) == R(X) == t for X in T)
    assert all(initial[j] - selected <= T[j] for j in ordinary)
    for _ in range(60):
        F = frozenset(rng.sample(sorted(E), rng.randrange(n + 1)))
        assert sum(R(F | T[j]) - R(F) for j in C) >= t * (n - R(F | A))
        totals["group inequalities"] += 1
    U, W = forest(T, reg, R, n)
    assert U is None
    assert all(len(dirs(X)) == q for X in W)
    totals["successful rearrangements"] += 1


if __name__ == "__main__":
    intersections()
    print(dict(totals), flush=True)
    for q in range(1, 5):
        for t in range(2, 6):
            n = t * ((3 * q + t - 1) // t) + q + 6
            concentrated(n, t, q)
        print(q, dict(totals), flush=True)
