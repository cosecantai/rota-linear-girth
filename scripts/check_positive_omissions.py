"""Checks for positive-omissions.md. Python 3.10 or later.

The finite path tests use small arrays, outside the numerical theorem.
The inequalities use exact integer arithmetic at some large parameter values.
"""

from collections import Counter, defaultdict
from random import Random
from math import log

count = Counter()
rand = Random(12079)


def ceildiv(a, b):
    return (a + b - 1) // b


def depth(h, H):
    d = 0
    while h < H:
        h *= 256
        d += 1
    return d


def budget(p):
    return 16 ** (p + 1) - 1


def arithmetic():
    ks = set(range(1, 125))
    for power in [1, 2, 3, 4, 5, 8, 10, 12, 20, 50]:
        for shift in range(-2, 3):
            ks.add(256**power // 2 + shift)
    for b in (2, 3, 4, 6, 8, 16, 59, 1000, 10**6):
        for k in sorted(ks):
            H = 2 * k
            n = 10**18 * b**4 * k + (k % 2)
            N = n * n
            a = n // 2
            L = 10**8 * b**4
            l = 100 * b * b
            U = 10**6 * b**4
            un = n // U
            assert log(2) + 2 * log(n) + log(n + 1) < n // (36 * b)
            assert log(16 * b) + log(n) < n // (48 * b)
            assert a >= 4 * k - 3
            assert (
                a * n // (2 * b) - (10**6 * b * b + 1) * n * k >= 10**6 * b * b * n * H
            )
            assert (n // (1024 * b**3)) * (2048 * b**3) >= n
            assert (n // b - k) * (n // b) > n * (1 + 2 * k)
            # Direct repair, including length restrictions and the count in section 4.
            t = n // (4 * b)
            assert N // (2 * b) - (6 * k + 5) * n >= (t + 3 * k + n // L) * n
            assert (n * t) // (2048 * b**3) - ceildiv(N, U) - (
                6 * k + 7
            ) * n >= ceildiv(100 * N, U)
            assert t - 2 * k - 1 >= n // (16 * b) and t // 2 - 1 >= n // (16 * b)
            d = t = n // (16 * b)
            w = 300 * b * un
            assert 400 * b * un - 4 * k - 1 - n // L >= w
            assert (
                100 * ((t - k) * d - (3 * k + n // L) * t) >= 99 * t * d > 100 * k * t
            )
            assert 99 * (w - 1 - 2 * k) > 90 * w
            assert 10 * (n * (d + 1 + t) + k * w * (2 * (d + 1) + t)) < w * t * d
            assert (
                2 * b * b * ((n // b - 21000 * k) ** 2 - n * (2 * k + 1 + n // l)) >= N
            )
            assert (
                1000 * b * b * ((10**6 * b * b + 1) * n * k + 10**6 * b * b * n * H) < N
            )
            assert (
                a * n // (2 * b)
                - ceildiv(16 * N, 1000 * b)
                - (4 * k + 1) * n
                - ceildiv(N, 1000 * b * b)
            ) > a * n // (16 * b)
            assert (8 + 32 * 800) * n * k * U <= N
            # Sum costs by the exact step function of the deficit.
            total = 0
            for p in range(depth(1, H) + 1):
                v = ceildiv(H, 256 ** max(0, (p - 1) // 2))
                T = budget(p)
                lower = ceildiv(H, 256**p)
                upper = min(k, ceildiv(H, 256 ** (p - 1)) - 1) if p else 0
                total += max(0, upper - lower + 1) * T
                assert T <= 128 * H and T * v <= 4352 * H
                assert 80 * T <= 20480 * k and 1000 * 160 * L * T < n
                assert 399999 * n >= 64 * v * 80 * T
                assert (64 * b * b * H - k + 1) // (2 * b * b) > 6 * k
                pp = max(0, (p - 1) // 2)
                B = 1 + 4 * budget(pp) if p else 1
                assert depth(v, H) <= pp
                if p >= 2:
                    assert ceildiv(H, 256 ** (p - 1)) + p <= v
                for j in range(p + 1):
                    if j:
                        B = 1 + 4 * B
                    assert B <= T
                    lo = ceildiv(H, 256**j)
                    hi = ceildiv(H, 256 ** (j - 1)) - 1 if j else H
                    for h in {lo, hi, (lo + hi) // 2}:
                        assert depth(h, H) == j
                        assert (
                            10**6 * b * b * h - 256 * b * b * h - 3 * h - 1
                            >= 800000 * b * b * h
                        )
                        if j:
                            m = min(256 * h, H)
                            assert depth(m, H) == j - 1 and 200000 * h >= 4 * m
                            assert m == H or 256 * b * b * h + m <= 256 * b * b * m
                            s = (B - 1) // 4
                            assert 5 * T - B + 1 + 3 * s == 5 * T - s
                        count["induction tests"] += 1
            assert total <= 800 * k


def grid(n, extra):
    t = n + extra
    while True:
        R = rand.sample(range(t), n)
        C = rand.sample(range(t), n)
        G = [[(x + y) % t for x in R] for y in C]
        J = max(Counter(x for col in G for x in col).values())
        if J < n:
            count["max frequency per thousand"] = max(
                count["max frequency per thousand"], J * 1000 // n
            )
            return G


def rowsets(G):
    return list(map(frozenset, zip(*G)))


def paths(A, B):
    # Pair common labels up to the smaller multiplicity.
    left = defaultdict(list)
    right = defaultdict(list)
    for i, (x, y) in enumerate(zip(A, B)):
        left[x].append(i)
        right[y].append(i)
    nextrow = {}
    starts = []
    for x in left:
        for i, j in zip(right[x], left[x]):
            nextrow[i] = j
        starts.extend(left[x][len(right[x]) :])
    used = set()
    for r in starts:
        R = [r]
        while R[-1] in nextrow:
            assert len(R) <= len(A)
            R.append(nextrow[R[-1]])
        assert not used.intersection(R) and len(set(R)) == len(R)
        used.update(R)
        yield A[r], B[R[-1]], R


def switch(G, y, e, P):
    for j in P:
        G[y][j], G[e][j] = G[e][j], G[y][j]


def run_routing(n, extra, trials):
    G = grid(n, extra)
    V = list(map(set, G))
    rows = rowsets(G)
    for _ in range(trials):
        x, y, d, e = rand.sample(range(n), 4)
        start = {z: (w, R) for z, w, R in paths(G[y], G[e])}
        lost = set()
        for i in range(n):
            a, t, z = G[x][i], G[y][i], G[d][i]
            if t in V[x] or a in V[d]:
                continue
            if z in V[y]:
                if z not in start:
                    continue
                w, P = start[z]
                if i in P:
                    continue
                assert w not in lost
                lost.add(w)
                count["routes using a path"] += 1
                count["longest path"] = max(count["longest path"], len(P))
            else:
                w, P = z, []
            G[x][i], G[y][i], G[d][i] = t, z, a
            switch(G, y, e, P)
            assert set(G[x]) == V[x] - {a} | {t}
            assert set(G[y]) == V[y] - {t} | {w}
            assert set(G[d]) == V[d] - {z} | {a}
            assert set(G[e]) == (V[e] - {w} | {z} if P else V[e])
            switch(G, y, e, P)
            G[x][i], G[y][i], G[d][i] = a, t, z
            count["routes"] += 1
        count["simultaneous paths"] = max(count["simultaneous paths"], len(lost))
    assert rows == rowsets(G)


def fix_duplicate(G, marks):
    n = len(G)
    absent = lambda x, c: x not in G[c]
    for X, col in enumerate(G):
        c = Counter(col)
        for i, x in enumerate(col):
            if c[x] > 1 and (X, i) not in marks:
                break
        else:
            continue
        break
    else:
        raise ValueError("no free duplicate")
    D = [d for d in range(n) if absent(x, d) and (d, i) not in marks]
    rand.shuffle(D)
    ztoD = {G[d][i]: d for d in D}
    for d in D:
        if absent(G[d][i], X):
            switch(G, X, d, [i])
            count["duplicate direct"] += 1
            return
    for e in rand.sample(range(n), n):
        if e == X:
            continue
        for z, w, P in paths(G[X], G[e]):
            if z not in ztoD or not absent(z, e):
                continue
            if i in P or any((X, j) in marks or (e, j) in marks for j in P):
                continue
            d = ztoD[z]
            assert e != d
            if w in G[X]:
                assert G[e].count(w) > 1
                count["surplus endpoint"] += 1
            switch(G, X, d, [i])
            switch(G, X, e, P)
            count["duplicate paths"] += 1
            return
    raise AssertionError(("failed small fixture", X, i, len(D)))


def run_marks(n, extra):
    G = grid(n, extra)
    perm = rand.sample(range(n), n)
    orig = [x[:] for x in G]
    fixed = {}
    rows = rowsets(G)

    def score():
        return sum(len(set(z)) for z in G)

    for i in rand.sample(range(n), n):
        x = perm[i]
        wanted = rand.choice(list(rows[i]))
        y = next(j for j in range(n) if G[j][i] == wanted)
        switch(G, x, y, [i])
        fixed[x, i] = wanted
        assert n * n - score() <= 2
        while (before := score()) < n * n:
            fix_duplicate(G, fixed)
            assert score() > before
        assert all(G[c][r] == v for (c, r), v in fixed.items())
        assert rowsets(G) == rows
        assert sum(len(set(g) - set(r)) for g, r in zip(G, orig)) <= 8 * len(fixed)
        count["mark insertions"] += 1


def surplus():
    # Repeated elements in the second column can be the path endpoint.
    # This branch is rare when restoring one mark at a time.
    for n in (5, 7):
        for _ in range(400):
            A = [rand.randrange(n) for i in range(n)]
            B = [rand.choice([z for z in range(n) if z != x]) for x in A]
            U = Counter(A)
            V = Counter(B)
            for z, w, P in paths(A, B):
                assert U[z] > V[z] and V[w] > U[w]
                if V[z]:
                    continue
                C, D = A[:], B[:]
                switch([C, D], 0, 1, P)
                assert Counter(C) == U - Counter([z]) + Counter([w]) and Counter(
                    D
                ) == V - Counter([w]) + Counter([z])
                assert w not in A or B.count(w) > 1
                count["excess paths"] += 1
                if w in A:
                    count["repeated endpoint tests"] += 1


if __name__ == "__main__":
    arithmetic()
    for n, extra in [(52, 5), (69, 9), (77, 20), (93, 33), (120, 65), (81, 56)]:
        run_routing(n, extra, 600)
    for _ in range(12):
        run_marks(84, 25)
    surplus()
    for name in sorted(count):
        print(name, count[name])
