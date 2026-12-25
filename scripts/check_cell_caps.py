"""Capacity and return tests for three-per-cell.md and dual-packing.md."""

from collections import Counter
from functools import lru_cache
from random import Random
from check_vacancy_flag import vr, vbases
from check_original_walks import basis, rank

rng = Random(24202319)
stats = Counter()


def pack(n, m, R, rows, c, eta=0, guarantee=True, begin=None, extra=False):
    E = sorted(set.union(*rows))
    i = {x: q for q, B in enumerate(rows) for x in B}
    assert all(R(frozenset(B)) == len(B) for B in rows)
    assert sum(map(len, rows)) == n * m == len(E)

    def test(grid):
        assert sum(map(len, grid)) == len(frozenset.union(*grid))
        assert all(
            R(C) == len(C) <= n
            and max(Counter(i[x] for x in C).values(), default=0) <= c
            for C in grid
        )

    G = [frozenset() for _ in range(m)] if begin is None else begin
    while m * n - sum(map(len, G)) > eta:
        test(G)
        home = {x: j for j, C in enumerate(G) for x in C}
        visits = [(j, G, ()) for j, C in enumerate(G) if len(C) < n]
        rng.shuffle(visits)
        blocked = [set() for _ in rows]
        mark = {}
        candidate = E.copy()
        rng.shuffle(candidate)
        answer = None
        for j, Q, seen in visits:
            stats["visits"] += 1
            stats["revisits"] += j in seen
            counts = Counter(i[x] for x in Q[j])
            if extra:
                test(Q)
            assert len(Q[j]) < n
            assert sum(a == c for a in counts.values()) <= (n - 1) // c
            for q, num in counts.items():
                if num == c:
                    stats["newly full cells"] += sum(i[x] == q for x in G[j]) < c
                    blocked[q].add(j)
            for x in candidate:
                if x in mark or counts[i[x]] == c or R(Q[j] | {x}) <= len(Q[j]):
                    continue
                P = Q.copy()
                P[j] |= {x}
                if x not in home:
                    if answer is None:
                        answer = P
                        stats["moves on chosen paths"] += len(seen)
                        stats["success after return"] += j in seen
                    break
                h = home[x]
                assert h != j and x in P[h]
                P[h] -= {x}
                mark[x] = j
                visits.append((h, P, seen + (j,)))
            if answer is not None and not extra:
                break
        for q, B in enumerate(rows):
            assert c * len(blocked[q]) <= len(B & home.keys()) + len(B & mark.keys())
        if answer is None:
            stats["stalls"] += 1
            assert not guarantee
            return None
        G = answer
    test(G)
    stats["packings"] += 1
    return G


def test():
    for n in range(3, 13):
        for c in (2, 3):
            r = (n - 1) // c + (2 * n - 1) // c
            for m in sorted({n, max(1, r)}):
                for trial in range(24):
                    R0 = [set(range(i * n, i * n + n)) for i in range(m)]
                    va = n == 4 and trial >= 8
                    values = sum(
                        [
                            (
                                rng.sample(sorted(rng.choice(vbases)), 4)
                                if va
                                else (
                                    basis(n, rng)
                                    if trial % 2
                                    else rng.sample([1 << i for i in range(n)], n)
                                )
                            )
                            for _ in range(m)
                        ],
                        [],
                    )

                    @lru_cache(200000)
                    def R(C):
                        return (
                            vr(frozenset(values[x] for x in C))
                            if va
                            else rank(values[x] for x in C)
                        )

                    G = pack(
                        n, m, R, R0, c, guarantee=m >= r, extra=trial == 1 and n <= 7
                    )
                    stats["theorem range"] += m >= r
                    stats["Vamos in range"] += va and m >= r
                    stats["square with cap three"] += m == n and c == 3
                    stats["out of range"] += m < r
                    if G is not None:
                        assert all(len(C) == n for C in G)
    print(dict(stats))


if __name__ == "__main__":
    test()
