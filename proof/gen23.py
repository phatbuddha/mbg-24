#!/usr/bin/env python3
"""gen23.py - an independent generator for the lower bound B(23) >= 33.

Written from the mathematics in the note alone. It shares no code with the
repository, uses no library outside the Python standard library, and writes its
own counting circuits. It prints propositional formulas in DIMACS form.

THE WHOLE LOWER BOUND ("whole", 23 formulas). Suppose G is a broadcast graph with
23 vertices and 32 edges. By hand (see the note): every degree is at least two; a
vertex of degree two has neighbours of degree >= 3, one of them >= 4, and in every
broadcast it calls its neighbours in rounds 1 and 2, one of degree >= 4 first;
every vertex has a neighbour of degree >= 3. Order the possible pairs of
neighbour degrees of vertices of degree two as {3,4}, {4,4}, {3,5+}, {4+,5+}. The
last pair cannot be the first one that occurs in G (counting argument in the note).
So G has a vertex x whose pair is {3,4}, {4,4} or {3,5+}, while no pair that is
earlier in the order occurs. For each of the three pairs and each possible
broadcast tree from x (1 + 11 + 11 trees) there is one formula. It is satisfiable
whenever such a graph G exists with a five-round broadcast from all 23 vertices.

STEP C ALONE ("stepc", 17 formulas): the same with a prescribed degree sequence,
for the seven cases that Steps A and B of the note leave open.

usage: gen23.py whole PAIR TREE > file.cnf        PAIR is 34, 44 or 35
       gen23.py stepc CASE TREE > file.cnf
       gen23.py list
"""
import sys
from itertools import combinations, product

N, T = 23, 5

# name: ({degree: number of vertices}, deg p, deg q)
CASES = {
    "34-500": ({2: 10, 3: 8, 4: 5}, 4, 3),
    "34-600": ({2: 11, 3: 6, 4: 6}, 4, 3),
    "34-310": ({2: 10, 3: 9, 4: 3, 5: 1}, 4, 3),
    "34-410": ({2: 11, 3: 7, 4: 4, 5: 1}, 4, 3),
    "34-220": ({2: 11, 3: 8, 4: 2, 5: 2}, 4, 3),
    "34-301": ({2: 11, 3: 8, 4: 3, 6: 1}, 4, 3),
    "35-030": ({2: 11, 3: 9, 5: 3}, 5, 3),
}


# ---------------------------------------------------------------- broadcast trees
def full_tree(first, second, rounds=T):
    """Largest broadcast tree from a source x of degree two whose neighbours have
    degrees `first` (called in round 1) and `second` (round 2). All other
    vertices may call in every remaining round. Returns [(parent, round), ...]."""
    tree = [(None, 0), (0, 1), (0, 2)]
    limit = {0: 0, 1: first - 1, 2: second - 1}
    i = 1
    while i < len(tree):
        _, r = tree[i]
        for k in range(min(rounds - r, limit.get(i, rounds))):
            tree.append((i, r + 1 + k))
        i += 1
    return tree


def shape(tree, v=0):
    """Canonical form of a rooted tree; x's two children stay distinguishable by degree."""
    kids = [i for i, (p, _) in enumerate(tree) if p == v]
    forms = [shape(tree, k) for k in kids]
    return tuple(forms) if v == 0 else tuple(sorted(forms))


def trees(first, second, n=N, rounds=T):
    """All broadcast trees with exactly n vertices, up to isomorphism, as subtrees of the largest."""
    layer = {shape(full_tree(first, second, rounds)): full_tree(first, second, rounds)}
    size = len(next(iter(layer.values())))
    while size > n:
        new = {}
        for t in layer.values():
            parents = {p for p, _ in t}
            for v in range(3, len(t)):
                if v not in parents:
                    s = [((p - (p > v)) if p is not None else None, r) for i, (p, r) in enumerate(t) if i != v]
                    new.setdefault(shape(s), s)
        layer, size = new, size - 1
    return [layer[k] for k in sorted(layer)] if size == n else []


# ---------------------------------------------------------------- clauses and counters
class Formula:
    def __init__(self):
        self.nvars, self.clauses, self.name = 0, [], {}
        self.true = self.var("true")
        self.add(self.true)

    def var(self, *name):
        if name in self.name:
            return self.name[name]
        self.nvars += 1
        self.name[name] = self.nvars
        return self.nvars

    def fresh(self):
        self.nvars += 1
        return self.nvars

    def add(self, *lits):
        """Add a clause, dropping false constants and satisfied clauses."""
        lits = set(lits)
        if len(self.clauses) and (self.true in lits or any(-l in lits for l in lits)):
            return
        lits.discard(-self.true)
        self.clauses.append(sorted(lits, key=abs))

    def count(self, lits, top):
        """Return [c_1, ..., c_top], where c_k is true exactly when at least k of
        the literals are true. One counter cell per (prefix, k), both directions."""
        F = -self.true
        prev = [F] * top
        for i, x in enumerate(lits):
            cur = []
            for k in range(top):
                if k > i:
                    cur.append(F)
                    continue
                below = prev[k - 1] if k else self.true
                if prev[k] == F and below == self.true:
                    cur.append(x)
                    continue
                c = self.fresh()
                self.add(-prev[k], c)              # already k+1 before x
                self.add(-below, -x, c)            # k before x, and x
                self.add(prev[k], below, -c)       # c needs k before x
                self.add(prev[k], x, -c)           # c needs k+1 before x, or x
                cur.append(c)
            prev = cur
        return prev

    def at_most_one(self, lits):
        """At most one literal is true (pairs, or a chain for long lists)."""
        if len(lits) <= 6:
            for a, b in combinations(lits, 2):
                self.add(-a, -b)
            return
        s = self.fresh()
        for a, b in combinations(lits[:5], 2):
            self.add(-a, -b)
        for a in lits[:5]:
            self.add(-a, s)
        self.at_most_one([s] + lits[5:])


# ---------------------------------------------------------------- the formula
class StepC(Formula):
    def __init__(self, degrees, first, second, tree, sources, n=N, rounds=T):
        super().__init__()
        self.n, self.T = n, rounds
        assert len(tree) == n == sum(degrees.values())
        self.maxdeg = max(degrees)
        self.graph(degrees, first, second, tree)
        self.local()
        for s in sources:
            self.broadcast(s)

    def e(self, u, v):
        return self.E[min(u, v), max(u, v)]

    def nbrs(self, v):
        """Vertices that may be adjacent to v."""
        return [w for w in range(self.n) if w != v and self.e(v, w) != -self.true]

    def graph(self, degrees, first, second, tree):
        """Edges, the degree of every vertex, and the degree sequence.
        ge(v,d) is true exactly when deg(v) >= d."""
        n, true = self.n, self.true
        tree_edges = {(min(p, v), max(p, v)) for v, (p, _) in enumerate(tree) if p is not None}
        tdeg = [sum(v in uv for uv in tree_edges) for v in range(n)]
        fixed = {0: 2, 1: first, 2: second}
        full = {v for v, d in fixed.items() if tdeg[v] == d}      # no further edge possible
        self.E = {}
        for u, v in combinations(range(n), 2):
            if (u, v) in tree_edges:
                self.E[u, v] = true
            elif u in full or v in full:
                self.E[u, v] = -true
            else:
                self.E[u, v] = self.var("e", u, v)
        self.deg = {}
        for v in range(n):
            free = [self.e(v, w) for w in range(n) if w != v and self.e(v, w) not in (true, -true)]
            more = self.count(free, self.maxdeg + 1 - tdeg[v])
            for d in range(self.maxdeg + 2):
                self.deg[v, d] = true if d <= tdeg[v] else more[d - tdeg[v] - 1]
            self.add(self.deg[v, 2])
            self.add(-self.deg[v, self.maxdeg + 1])
        for v, d in fixed.items():
            self.add(self.deg[v, d])
            self.add(-self.deg[v, d + 1])
        for d in range(3, self.maxdeg + 1):
            want = sum(k for j, k in degrees.items() if j >= d)
            c = self.count([self.deg[v, d] for v in range(n)], want + 1)
            self.add(c[want - 1])
            self.add(-c[want])

    def ge(self, v, d):
        return self.true if d <= 2 else -self.true if d > self.maxdeg else self.deg[v, d]

    def local(self):
        """(b) A vertex of degree two has neighbours of degree >= 3, one of them >= 4.
        (c) Every vertex has a neighbour of degree >= 3."""
        for v in range(self.n):
            W = self.nbrs(v)
            for w in W:
                self.add(self.ge(v, 3), -self.e(v, w), self.ge(w, 3))
            for w, y in combinations(W, 2):
                self.add(self.ge(v, 3), -self.e(v, w), -self.e(v, y), self.ge(w, 4), self.ge(y, 4))
            some = []
            for w in W:
                h = self.fresh()
                self.add(-h, self.e(v, w))
                self.add(-h, self.ge(w, 3))
                some.append(h)
            self.add(*some)

    def broadcast(self, s):
        """A broadcast from s in T rounds, in normal form: every vertex is called once,
        and a vertex calls in consecutive rounds as soon as it is informed (a call
        after an idle round can be moved forward).
          I(v,r): v is informed after round r.    C(u,v,r): u calls v in round r.
          Z(u,r): u is informed before round r and calls nobody in it."""
        n, T_, true = self.n, self.T, self.true
        I = {}
        for v in range(n):
            for r in range(T_ + 1):
                I[v, r] = true if v == s or r == T_ else -true if r == 0 else self.var("I", s, v, r)
        for v in range(n):
            for r in range(T_):
                self.add(-I[v, r], I[v, r + 1])
        C = {}
        for r in range(1, T_ + 1):
            for u in range(n):
                for v in self.nbrs(u):
                    if v != s and (r > 1 or u == s):
                        c = C[u, v, r] = self.var("C", s, u, v, r)
                        self.add(-c, self.e(u, v))
                        self.add(-c, I[u, r - 1])
                        self.add(-c, -I[v, r - 1])
                        self.add(-c, I[v, r])
        for r in range(1, T_ + 1):
            for v in range(n):
                if v != s:
                    who = [C[u, v, r] for u in self.nbrs(v) if (u, v, r) in C]
                    self.add(I[v, r - 1], -I[v, r], *who)
                    self.at_most_one(who)
        Z = {}
        for u in range(n):
            for r in range(1, T_ + 1):
                if r == 1 and u != s:
                    continue
                z = Z[u, r] = self.var("Z", s, u, r)
                calls = [C[u, v, r] for v in self.nbrs(u) if (u, v, r) in C]
                self.at_most_one(calls)
                self.add(-I[u, r - 1], z, *calls)
                self.add(-z, I[u, r - 1])
                for c in calls:
                    self.add(-z, -c)
            for r in range(1, T_):
                if (u, r) in Z:
                    self.add(-Z[u, r], Z[u, r + 1])
            # a vertex of degree < d informed in round r makes at most d-2 calls (the source d-1)
            for d in range(3, self.maxdeg + 1):
                if u == s:
                    for r in range(d, T_ + 1):
                        self.add(self.ge(u, d), Z[u, r])
                else:
                    for r in range(1, T_ + 1):
                        if r + d - 1 <= T_:
                            self.add(self.ge(u, d), -I[u, r], Z[u, r + d - 1])
        # Doubling in every round would inform 2^T vertices. A vertex idle in round r
        # loses 2^(T-r) of them, so the losses add up to 2^T - n.
        spare = 2 ** T_ - n
        idle = {}
        for r in range(1, T_ + 1):
            top = spare // 2 ** (T_ - r) + 1
            idle[r] = [true] + self.count([Z[u, r] for u in range(n) if (u, r) in Z], top)
        for k in product(*[range(len(idle[r])) for r in range(1, T_ + 1)]):
            loss = [a * 2 ** (T_ - r) for r, a in enumerate(k, 1)]
            if sum(loss) > spare and all(sum(loss) - 2 ** (T_ - r) <= spare for r, a in enumerate(k, 1) if a):
                self.add(*[-idle[r][a] for r, a in enumerate(k, 1) if a])

    def dimacs(self, comment=""):
        lines = ["c " + l for l in comment.splitlines()]
        lines.append("p cnf %d %d" % (self.nvars, len(self.clauses)))
        lines += [" ".join(map(str, c)) + " 0" for c in self.clauses]
        return "\n".join(lines) + "\n"


PAIRS = {"34": (4, 3, ()), "44": (4, 4, ()), "35": (5, 3, (1,))}   # deg p, deg q, and which of them is only a lower bound


class Whole(StepC):
    """No degree sequence: exactly m edges and minimum degree two. `level` says which
    pairs of neighbour degrees are excluded for all vertices of degree two."""

    def __init__(self, pair, tree, sources, m=32, n=N, rounds=T):
        Formula.__init__(self)
        self.n, self.T, self.m, self.pair = n, rounds, m, pair
        assert len(tree) == n
        self.maxdeg = 5 + m - (n - 1)                    # no tree degree exceeds 5
        first, second, at_least = PAIRS[pair]
        self.graph_free({0: 2, 1: first, 2: second}, at_least, tree)
        self.local()
        self.exclude()
        for s in sources:
            self.broadcast(s)

    def graph_free(self, given, at_least, tree):
        """Edges and degrees. The tree has n-1 edges, so exactly m-n+1 more are chosen, and
        no degree exceeds the degree in the tree by more than that."""
        n, true, extra = self.n, self.true, self.m - self.n + 1
        tree_edges = {(min(p, v), max(p, v)) for v, (p, _) in enumerate(tree) if p is not None}
        tdeg = [sum(v in uv for uv in tree_edges) for v in range(n)]
        full = {v for v, d in given.items() if tdeg[v] == d and v not in at_least}
        self.E = {}
        for u, v in combinations(range(n), 2):
            self.E[u, v] = true if (u, v) in tree_edges else -true if u in full or v in full else self.var("e", u, v)
        self.deg = {}
        for v in range(n):
            free = [self.e(v, w) for w in range(n) if w != v and self.e(v, w) not in (true, -true)]
            more = self.count(free, extra)
            for d in range(self.maxdeg + 1):
                self.deg[v, d] = true if d <= tdeg[v] else more[d - tdeg[v] - 1] if d - tdeg[v] <= extra else -true
            self.add(self.deg[v, 2])
        for v, d in given.items():
            self.add(self.deg[v, d])
            if v not in at_least:
                self.add(-self.deg[v, d + 1])
        free = [l for l in self.E.values() if l not in (true, -true)]
        c = self.count(free, extra + 1)
        self.add(c[extra - 1])
        self.add(-c[extra])
        # the same count from the degrees: the sum of deg(v) - 2 is 2m - 2n
        k = 2 * self.m - 2 * n
        c = self.count([self.deg[v, d] for d in range(3, self.maxdeg + 1) for v in range(n) if self.deg[v, d] != -true], k + 1)
        self.add(c[k - 1])
        self.add(-c[k])

    def exclude(self):
        """Pair 44: no vertex of degree two has the pair {3,4}, so if one neighbour has degree 3,
        the other has degree >= 5. Pair 35: no pair {3,4} or {4,4}, so one neighbour has degree >= 5."""
        if self.pair == "34":
            return
        for v in range(self.n):
            for w, y in combinations(self.nbrs(v), 2):
                if self.pair == "44":
                    self.add(self.ge(v, 3), -self.e(v, w), -self.e(v, y), self.ge(w, 4), self.ge(y, 5))
                    self.add(self.ge(v, 3), -self.e(v, w), -self.e(v, y), self.ge(y, 4), self.ge(w, 5))
                else:
                    self.add(self.ge(v, 3), -self.e(v, w), -self.e(v, y), self.ge(w, 5), self.ge(y, 5))


def problems(part):
    """All problems of one part, as (part, name, tree number)."""
    if part == "whole":
        return [(part, name, i) for name, (a, b, _) in PAIRS.items() for i in range(len(trees(a, b)))]
    return [(part, c, i) for c, (_, a, b) in CASES.items() for i in range(len(trees(a, b)))]


def formula(part, name, tree_no, sources=range(N)):
    if part == "whole":
        return Whole(name, trees(*PAIRS[name][:2])[tree_no], sources)
    degrees, first, second = CASES[name]
    return StepC(degrees, first, second, trees(first, second)[tree_no], sources)


def main(argv):
    if argv == ["list"]:
        for part in ("whole", "stepc"):
            for p in problems(part):
                print(*p)
        return
    sys.stdout.write(formula(argv[0], argv[1], int(argv[2])).dimacs("gen23 " + " ".join(argv)))


if __name__ == "__main__":
    main(sys.argv[1:])
