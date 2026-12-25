"""Local tests of spread-omissions.md. Requires check_positive_omissions.py."""

from check_positive_omissions import paths, rowsets, switch, ceildiv
from random import Random
from collections import Counter, defaultdict
from itertools import permutations
from math import log, exp

R = Random(7852817)
out = Counter()


def test_sizes():
    F = 16**4
    C = 2 * 256**3
    T = lambda p: 256 ** (p + 1) - 1

    def depth(h, H):
        d = 0
        while h < H:
            h *= F
            d += 1
        return d

    ks = set(range(1, 1000))
    for p in (1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 25, 60):
        ks.update(F**p // 2 + e for e in (-2, -1, 0, 1, 2))
    for k in ks:
        H = 2 * k
        total = 0
        for p in range(depth(1, H) + 1):
            pp = max(0, (p - 1) // 2)
            v = ceildiv(H, F**pp)
            assert T(p) <= C * H and T(p) * v <= C * H
            assert depth(v, H) <= pp
            if p >= 2:
                assert ceildiv(H, F ** (p - 1)) + p <= v
            lo = ceildiv(H, F**p)
            hi = min(k, ceildiv(H, F ** (p - 1)) - 1) if p else 0
            total += T(p) * max(0, hi - lo + 1)
            L = 1 + 9 * T(pp) if p else 1
            for j in range(p + 1):
                if j:
                    L = 1 + 9 * L
                assert L <= T(p)
                a = ceildiv(H, F**j)
                b = ceildiv(H, F ** (j - 1)) - 1 if j else H
                for h in {a, b, (a + b) // 2}:
                    assert depth(h, H) == j
                    for B in (8, 10**8):
                        V = 2 * B + 2
                        if v < H:
                            q = T(depth(v, H))
                            assert p >= 3 and 1 + 8 * q <= 9 * q
                            assert 1 + 9 * q <= L
                        if j:
                            m = min(F * h, H)
                            assert depth(m, H) == j - 1
                            q = (L - 1) // 9
                            assert 10 * T(p) - L + 1 + 8 * q == 10 * T(p) - q
                            assert V * h + B * m <= (2 if m == H else 1) * V * m
                        else:
                            assert h == H
                        out["recursive inequalities"] += 1
        assert total**2 <= (2 * 256**2) ** 2 * H * k


def latin(n):
    # Starts with n heavy labels and then splits some by row.
    heavy = set(R.sample(range(n), n * 2 // 5))
    A = list(range(n))
    B = list(range(n))
    R.shuffle(A)
    R.shuffle(B)
    G = [[(i + j) % n for i in A] for j in B]
    # Permute two columns on alternating cycles.
    for _ in range(n * 2):
        y, e = R.sample(range(n), 2)
        loc = {v: i for i, v in enumerate(G[y])}
        i = R.randrange(n)
        rows = [i]
        while (j := loc[G[e][i]]) != rows[0]:
            rows.append(j)
            i = j
        switch(G, y, e, rows)
    for g in G:
        for i, v in enumerate(g):
            if v not in heavy:
                g[i] += n * R.randrange(2)
    for g in G:
        assert len(set(g)) == n and heavy <= set(g)
    for row in rowsets(G):
        assert len(row) == n
    return G, heavy


def score(G):
    return sum(len(set(g)) for g in G)


def route_test(n, nt):
    G, H = latin(n)
    loc = [{v: i for i, v in enumerate(g)} for g in G]
    V = list(map(set, G))
    lists = {}

    def path(c, e, v, avoid):
        if v not in V[c]:
            return []
        if v in V[e]:
            return None
        if (c, e) not in lists:
            lists[c, e] = {a: Q for a, _, Q in paths(G[c], G[e])}
        P = lists[c, e][v]
        return None if set(P) & avoid else P

    for _ in range(nt):
        X, Y, D, F, Q, U, A, B, C = R.sample(range(n), 9)
        fixed = defaultdict(set)
        masks = Counter()
        for i in range(n):
            x, y, d = G[X][i], G[Y][i], G[D][i]
            if y in V[X]:
                continue
            if x in H:
                if d in H:
                    continue
                j = loc[D][x]
                t = loc[F][x]
                w = G[F][j]
                v = G[X][t]
                u = G[U][t]
                if w in H or v in H or u in H or v in V[U] or len({i, j, t}) < 3:
                    continue
                chain = 3
                changes = {X: (v, y), Y: (y, d), D: (d, w), F: (w, u), U: (u, v)}
                checks = [(Y, A, d, {i}), (D, B, w, {i, j}), (F, C, u, {j, t})]
                swaps = [(X, D, i), (X, Y, i), (D, F, j), (F, X, t), (F, U, t)]
            else:
                if x in V[D] or d not in H:
                    continue
                j = loc[Y][d]
                t = loc[F][d]
                r = loc[Q][d]
                if len({i, j, t, r}) < 4:
                    continue
                w, p, v, u = G[F][j], G[Q][t], G[D][r], G[U][r]
                if H & {w, p, v, u} or v in V[U]:
                    continue
                chain = 4
                changes = {
                    X: (x, y),
                    Y: (y, w),
                    D: (v, x),
                    F: (w, p),
                    Q: (p, u),
                    U: (u, v),
                }
                checks = [(Y, A, w, {i, j}), (F, B, p, {j, t}), (Q, C, u, {t, r})]
                swaps = [
                    (X, D, i),
                    (X, Y, i),
                    (Y, F, j),
                    (F, Q, t),
                    (Q, D, r),
                    (Q, U, r),
                ]
            Ps = [path(a, b, v, avoid) for a, b, v, avoid in checks]
            if None in Ps:
                continue
            mask = tuple(int(bool(P)) for P in Ps)
            masks[chain, mask] += 1
            for (a, b, v, _), P in zip(checks, Ps):
                if P:
                    z = G[b][P[-1]]
                    changes[b] = (z, v)
                    changes[a] = (changes[a][0], z)
                    out["longest alternating path"] = max(
                        out["longest alternating path"], len(P)
                    )
            # All proposals using the given roles have distinct losses in each receiver.
            for c, (loss, gain) in changes.items():
                k = chain, mask, c
                assert loss not in fixed[k] and gain not in V[c]
                fixed[k].add(loss)
            M = G[:]
            for c in changes:
                M[c] = G[c][:]
            for a, b, row in swaps:
                switch(M, a, b, [row])
            for (a, b, _, _), P in zip(checks, Ps):
                switch(M, a, b, P)
            for c, (loss, gain) in changes.items():
                assert set(M[c]) == (V[c] - {loss}) | {gain}
                assert len(set(M[c])) == n
            assert rowsets(M) == rowsets(G)
            out[f"{chain}-copy moves"] += 1
            out[f"{sum(mask)} supporting paths"] += 1
            out["maximum receivers"] = max(out["maximum receivers"], len(changes) - 1)
        if masks:
            out["simultaneous proposals"] = max(
                out["simultaneous proposals"], max(masks.values())
            )
            out["tuples with several proposals"] += int(max(masks.values()) >= 2)


def duplicate_test(n, nt):
    for _ in range(nt):
        G, H = latin(n)
        # Reassign some entries within rows at light positions only.
        for i in range(n):
            cols = [c for c, g in enumerate(G) if g[i] not in H]
            R.shuffle(cols)
            for a, b in zip(cols[::2], cols[1::2]):
                switch(G, a, b, [i])
        V = list(map(set, G))
        loc = [{v: i for i, v in enumerate(g)} for g in G]
        mult = list(map(Counter, G))
        saved = rowsets(G)
        base = score(G)
        for _ in range(n * 12):
            Y, D, F, Q, U, A, B, C = R.sample(range(n), 8)
            for i in range(n):
                x = G[Y][i]
                if mult[Y][x] < 2 or x in V[D]:
                    continue
                z = G[D][i]
                if z not in H:
                    continue
                j = loc[Y][z]
                t = loc[F][z]
                r = loc[Q][z]
                if len({i, j, t, r}) < 4:
                    continue
                w, p, v, u = G[F][j], G[Q][t], G[D][r], G[U][r]
                if H & {w, p, v, u} or v in V[U]:
                    continue
                checks = [(Y, A, w, {i, j}), (F, B, p, {j, t}), (Q, C, u, {t, r})]
                add = []
                for a, b, g, skip in checks:
                    if g not in V[a]:
                        continue
                    if g in V[b]:
                        break
                    P = next(P for start, end, P in paths(G[a], G[b]) if start == g)
                    if skip & set(P):
                        break
                    add.append((a, b, P))
                else:
                    M = [z[:] for z in G]
                    for a, b, row in [
                        (Y, D, i),
                        (Y, F, j),
                        (F, Q, t),
                        (Q, D, r),
                        (Q, U, r),
                    ]:
                        switch(M, a, b, [row])
                    for a, b, P in add:
                        switch(M, a, b, P)
                    assert rowsets(M) == saved
                    assert score(M) > base
                    for c in M:
                        u = Counter(c)
                        assert all(u[z] == 1 for z in H)
                    out["four-copy duplicate repairs"] += 1
                    out["supporting paths on improper columns"] += len(add)
                    if any(G[b][P[-1]] in V[a] for a, b, P in add):
                        out["surplus endpoint in duplicate repair"] += 1


def check_entropy():
    # Integral upper bound row by row for small multiplicity matrices.
    for m in range(2, 8):
        perms = list(permutations(range(m)))
        for rep in range(45):
            k = R.randrange(1, 12)
            rows = [[0] * m for i in range(m)]
            for _ in range(k):
                for i, j in enumerate(R.choice(perms)):
                    rows[i][j] += 1

            def permanent(rows):
                s = 0
                for q in perms:
                    val = 1
                    for i, j in enumerate(q):
                        val *= rows[i][j]
                    s += val
                return s

            assert permanent(rows) >= (k / exp(1)) ** m
            for i in range(m):
                if R.randrange(2):
                    for j in range(m):
                        if R.randrange(2):
                            rows[i][j] = 0
            M = max(map(max, rows))
            tot = permanent(rows)
            if tot:

                def I(d):
                    return ((M + d) * log(M + d) - M * log(M) - d) / d

                assert log(tot) <= sum(I(sum(r)) for r in rows) + 1e-10
            out["entropy examples"] += 1


if __name__ == "__main__":
    test_sizes()
    check_entropy()
    for n in (42, 54, 60, 75):
        route_test(n, 4000)
    duplicate_test(36, 24)
    for x in sorted(out):
        print(x, out[x])
