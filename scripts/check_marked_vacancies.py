"""Finite checks of the marked-vacancies argument. Run with assertions on."""

from collections import Counter, deque
from functools import lru_cache
from random import Random
from check_original_walks import rank, basis
from check_vacancy_flag import vr, vbases

rng = Random(531217)
count = Counter()


def exchange(B, D, P, Q, R):
    # Common elements must be excluded from both allowed sets.
    r = len(B)
    assert r == len(D) == R(B) == R(D)
    assert P <= B and Q <= D and not (P & D or Q & B)
    locked = (B - P) | (D - Q)
    assert R(locked) < r
    eligible = frozenset(x for x in P | Q if R(locked | {x}) > R(locked))
    adj = {}
    for x in eligible:
        T = D if x in P else B
        adj[x] = [y for y in T & eligible if R((T - {y}) | {x}) == r]
        assert adj[x]
    best = None
    for x in adj:
        walk = deque([(x,)])
        seen = {x}
        while walk:
            p = walk.popleft()
            if best and len(p) >= len(best):
                break
            for y in adj[p[-1]]:
                if y == x:
                    best = p
                    break
                if y not in seen:
                    walk.append(p + (y,))
                    seen.add(y)
        if best and len(best) == 2:
            break
    assert best
    A = P.intersection(best)
    U = Q.intersection(best)
    assert len(A) == len(U) > 0
    assert R((B - A) | U) == R((D - U) | A) == r
    count["exchanges"] += 1
    count["non_singleton"] += int(len(A) > 1)
    return A, U


class Check:
    def __init__(self, n, r, k, v, color, vamos=False):
        assert n >= 15 * k
        self.n, self.r, self.k = n, r, k
        self.v, self.row = v, color
        self.E = frozenset(range(n * r))
        self.a = n - 7 * k
        self.reserve = range(n - 5 * k, n)

        @lru_cache(50000)
        def R(T):
            return vr(frozenset(v[i] for i in T)) if vamos else rank(v[i] for i in T)

        self.R = R
        self.input = [frozenset(x for x in self.E if color[x] == i) for i in range(n)]
        assert all(R(S) == r == len(S) for S in self.input)

    def verify(self, G, Z, B=None, x=None):
        assert frozenset.union(*G) == self.E - ({x} if x is not None else set())
        for j, C in enumerate(G):
            assert self.R(C) == len(C) == self.r - int(j == B)
            assert len(C & Z) == len({self.row[z] for z in C & Z})

    def balance(self, G, Z):
        self.verify(G, Z)
        while True:
            M = [len(C & Z) for C in G]
            if max(M) < 2 * self.k:
                return G
            j, l = M.index(max(M)), M.index(min(M))
            taken = {self.row[z] for z in G[l] & Z}
            P = frozenset([z for z in G[j] & Z if self.row[z] not in taken][: M[l] + 1])
            A, U = exchange(G[j], G[l], P, G[l] - Z, self.R)
            G[j], G[l] = (G[j] - A) | U, (G[l] - U) | A
            self.verify(G, Z)
            count["balance"] += 1
            assert sum(len(C & Z) ** 2 for C in G) < sum(t * t for t in M)

    def insert(self, G, Z, x, order, audit=False):
        R, r, n = self.R, self.r, self.n
        assert x in Z and all(len(A & Z) <= self.k for A in self.input)
        j = next(i for i, C in enumerate(G) if x in C)
        base = G.copy()
        base[j] = base[j] - {x}
        assert all(len(C & Z) < 2 * self.k for C in base)
        self.verify(base, Z, j, x)
        home = {z: i for i, C in enumerate(base) for z in C}
        todo = deque([(j, base, (j,), None)])
        labels = set()
        W = base.copy()
        processed = base.copy()
        ans = None
        dest = [set() for _ in G]
        for i, C in enumerate(base):
            for z in C & Z:
                dest[self.row[z]].add(i)
        witnesses = [[] for C in G]
        while todo:
            C, S, path, arrive = todo.popleft()
            L = S[C]
            seen = {self.row[z] for z in L & Z}
            assert len(L & Z) == len(seen) <= self.a
            count["nodes"] += 1
            count["revisits"] += int(C in path[:-1])
            count["depth"] = max(count["depth"], len(path) - 1)
            if arrive is not None:
                assert arrive in processed[C] and R(L | {arrive}) == r
                processed[C] = processed[C] - {arrive}
            assert processed[C] <= L
            if audit:
                self.verify(S, Z, C, x)
                witnesses[C].append(L)
                assert all(C in self.reserve or C in dest[i] for i in seen)
            if self.row[x] not in seen and R(L | {x}) == r and ans is None:
                ans = S.copy()
                ans[C] = L | {x}
                self.verify(ans, Z)
                count["successes"] += 1
                count["nontrivial"] += int(len(path) > 1)
                if not audit:
                    return ans
            for z in order:
                if z in labels or z == x or (z in Z and self.row[z] in seen):
                    continue
                if R(L | {z}) < r:
                    continue
                B = home[z]
                assert B != C and z in S[B]
                T = S.copy()
                T[C] = L | {z}
                T[B] = T[B] - {z}
                if z in Z:
                    dest[self.row[z]].add(C)
                if len(T[B] & Z) > self.a:
                    assert len(T[B] & Z) == self.a + 1
                    D = min(self.reserve, key=lambda i: len(T[i] & Z))
                    d = len(T[D] & Z)
                    assert 5 * d <= n and D != B
                    old = S[B]
                    assert processed[B] <= old
                    untouched = self.E - Z - labels
                    assert R(processed[B] | untouched) == R(processed[B])
                    blocked = {self.row[y] for y in T[D] & Z}
                    P = frozenset(
                        [y for y in T[B] & Z - base[B] if self.row[y] not in blocked][
                            : d + 1
                        ]
                    )
                    assert len(P) == d + 1 and P <= labels
                    Q = (T[D] - Z) & labels
                    A, U = exchange(old, T[D], P, Q, R)
                    assert not z in A | U
                    T[B], T[D] = (T[B] - A) | U, (T[D] - U) | A
                    assert (
                        len(T[B] & Z) <= self.a and len(T[D] & Z) <= 2 * d + 1 <= self.a
                    )
                    self.verify(T, Z, B, x)
                    count["lighten"] += 1
                    count["parent_donor"] += int(C == D)
                    count["max_lighten_depth"] = max(
                        count["max_lighten_depth"], len(path)
                    )
                assert R(T[B] | {z}) == r
                labels.add(z)
                W[B] = W[B] - {z}
                assert W[B] <= T[B]
                todo.append((B, T, path + (B,), z))
        assert ans is not None
        assert W == processed
        for B in range(n):
            assert len(witnesses[B]) + len(W[B]) == r
            for L in witnesses[B]:
                assert W[B] <= L
            for i, A in enumerate(self.input):
                # In a diagnostic continuation after success, discard the hand.
                U = A - labels - {x}
                if B not in self.reserve and B not in dest[i]:
                    assert R(W[B] | U) == R(W[B])
                count["containment_tests"] += 1
        assert all(len(cols) <= 2 * self.k for cols in dest)
        count["exhausted"] += 1
        return ans


def planted(k):
    n = 15 * k
    a = n - 7 * k
    steps = a + 3
    r = steps + 3
    v = [1 << (x % r) for x in range(n * r)]
    G = [frozenset(range(i * r, (i + 1) * r)) for i in range(n)]
    color = [None] * len(v)
    priority = []
    marks = {0}

    def force(col, slot, row):
        x = col * r + slot
        color[x] = row
        marks.add(x)

    # Basis columns contain one vector with last nonzero coordinate i
    # for each i. Give each row that same triangular property.
    for i in range(steps):
        j = i + 1
        v[j * r + i + 1] |= 1 << i
        force(j, i, i)
        force(j, i + 1, i + 3)
        if i + 1 < steps:
            force(j, r - 2, i + 1)
            force(j, r - 1, i + 4)
        priority += [j * r + i, i + 1]
    color[0] = n - 1
    for i in range(r):
        entries = range(i, n * r, r)
        taken = {color[z] for z in entries}
        rest = iter(sorted(set(range(n)) - taken))
        for z in entries:
            if color[z] is None:
                color[z] = next(rest)
    test = Check(n, r, k, v, color)
    order = priority + sorted(test.E - set(priority))
    start = count["lighten"]
    test.insert(G, frozenset(marks), 0, order, True)
    assert count["lighten"] > start
    count["planted"] += 1


def routine():
    for n, r, k, times in [(30, 4, 2, 24), (45, 7, 3, 8), (30, 31, 2, 2)]:
        for j in range(times):
            vamos = r == 4 and j % 3 == 0
            v = []
            for i in range(n):
                if vamos:
                    v.extend(rng.sample(sorted(rng.choice(vbases)), r))
                elif j % 2:
                    v.extend(basis(r, rng))
                else:
                    v.extend(rng.sample([1 << i for i in range(r)], r))
            check = Check(n, r, k, v, [x // r for x in range(n * r)], vamos)
            G = check.input.copy()
            marks = sum([rng.sample(sorted(C), k) for C in check.input], [])
            rng.shuffle(marks)
            order = rng.sample(sorted(check.E), n * r)
            Z = frozenset()
            for idx, x in enumerate(marks):
                Z |= {x}
                G = check.insert(G, Z, x, order, idx == n * k - 1 and r <= 7)
                G = check.balance(G, Z)
            count["complete"] += 1
            count["vamos"] += int(vamos)


def exchanges():
    for r in range(3, 10):
        B = frozenset(range(r))
        D = frozenset(range(r, 2 * r))
        for j in range(350):
            v = basis(r, rng) + basis(r, rng)

            def R(S):
                return rank(v[i] for i in S)

            p = rng.randrange(1, r + 1)
            P = frozenset(rng.sample(sorted(B), p))
            Q = frozenset(rng.sample(sorted(D), r + 1 - p))
            exchange(B, D, P, Q, R)


if __name__ == "__main__":
    for k in (4, 5):
        planted(k)
        print(k, dict(count), flush=True)
    routine()
    exchanges()
    print(dict(count))
