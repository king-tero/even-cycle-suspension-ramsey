#!/usr/bin/env python3
"""Finite checks for cycle-suspension constructions. Run: python3 verify.py

Uses only the standard library. Checks exact finite models and deliberately
corrupted controls; it does not replace the proofs for arbitrary parameters.
All checks remain explicit, and optimized Python execution is rejected.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial
import sys


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def reject(check, message):
    try:
        check()
    except VerificationError:
        return
    raise VerificationError("Negative control was not detected: " + message)


class Field:
    """Polynomial-basis arithmetic, with independently built operation tables."""
    def __init__(self, p, modulus):
        self.p, self.modulus = p, modulus
        self.degree = len(modulus) - 1
        self.q = p ** self.degree
        digits = [tuple((x // p**i) % p for i in range(self.degree))
                  for x in range(self.q)]
        def encode(a):
            return sum((x % p) * p**i for i, x in enumerate(a))
        def multiply(a, b):
            c = [0] * (2*self.degree-1)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    c[i+j] = (c[i+j]+x*y) % p
            for i in range(len(c)-1, self.degree-1, -1):
                for j in range(self.degree):
                    c[i-self.degree+j] = (c[i-self.degree+j]-c[i]*modulus[j]) % p
            return encode(c[:self.degree])
        self.add = [[encode([x+y for x, y in zip(a, b)]) for b in digits]
                    for a in digits]
        self.mul = [[multiply(a, b) for b in digits] for a in digits]
        self.neg = [encode([-x for x in a]) for a in digits]
        self.inv = [0] + [next((y for y in range(1, self.q)
                               if self.mul[x][y] == 1), None)
                          for x in range(1, self.q)]
        require(None not in self.inv, "The field modulus is reducible")

    def sub(self, a, b):
        return self.add[a][self.neg[b]]

    def power(self, a, n):
        out = 1
        while n:
            if n & 1:
                out = self.mul[out][a]
            a = self.mul[a][a]
            n //= 2
        return out

    def total(self, values):
        out = 0
        for x in values:
            out = self.add[out][x]
        return out

    def validate(self):
        for a, b, c in product(range(self.q), repeat=3):
            require(self.mul[self.mul[a][b]][c] == self.mul[a][self.mul[b][c]],
                    "Field associativity")
            require(self.mul[a][self.add[b][c]] ==
                    self.add[self.mul[a][b]][self.mul[a][c]], "Distributivity")
        require(all(self.power(a, self.q) == a for a in range(self.q)),
                "Field Frobenius")


class Ring:
    def __init__(self, field, length):
        self.f, self.n = field, length
        self.zero = (0,) * length
        self.one = (1,) + (0,) * (length-1)

    def add(self, a, b):
        return tuple(self.f.add[x][y] for x, y in zip(a, b))

    def neg(self, a):
        return tuple(self.f.neg[x] for x in a)

    def mul(self, a, b):
        f = self.f
        return tuple(f.total(f.mul[a[j]][b[i-j]] for j in range(i+1))
                     for i in range(self.n))

    def inv(self, a):
        f = self.f
        require(a[0] != 0, "Polynomial inverse of a nonunit")
        b = [f.inv[a[0]]]
        for i in range(1, self.n):
            b.append(f.neg[f.mul[b[0]][f.total(f.mul[a[j]][b[i-j]]
                                              for j in range(1, i+1))]])
        return tuple(b)


class MatrixGroup:
    """The determinant-one truncated-polynomial model, including its quotient."""
    def __init__(self, f, ell):
        self.f, self.ell = f, ell
        self.even = ell % 2 == 0
        self.n = ell//2+1 if self.even else (ell+1)//2
        self.ring = r = Ring(f, self.n)
        self.identity = (r.one, r.zero, r.zero, r.one)
        elements = []
        for aa in product(range(f.q), repeat=self.n-1):
            A = (1,) + aa
            for bb in product(range(f.q), repeat=self.n-int(self.even)):
                B = bb + ((0,) if self.even else ())
                for cc in product(range(f.q), repeat=self.n-2):
                    C = (0, f.neg[B[0]]) + cc
                    D = r.mul(r.add(r.one, r.mul(B, C)), r.inv(A))
                    elements.append((A, B, C, D))
        self.elements = tuple(elements)
        self.index = {g: i for i, g in enumerate(elements)}
        self.curve = tuple(self.s(x) for x in range(f.q))
        self.central = tuple(self.z(x) for x in range(f.q))
        expected = f.q ** ((3*self.n-4) if self.even else (3*self.n-3))
        require(len(elements) == expected, "Matrix-group order")

    def canonical(self, a):
        if not self.even:
            return a
        A, B, C, D = a
        return A, B[:-1]+(0,), C, D

    @lru_cache(None)
    def multiply(self, x, y):
        r = self.ring
        A, B, C, D = x
        E, F, G, H = y
        return self.canonical((r.add(r.mul(A, E), r.mul(B, G)),
                               r.add(r.mul(A, F), r.mul(B, H)),
                               r.add(r.mul(C, E), r.mul(D, G)),
                               r.add(r.mul(C, F), r.mul(D, H))))

    @lru_cache(None)
    def inverse(self, x):
        A, B, C, D = x
        return self.canonical((D, self.ring.neg(B), self.ring.neg(C), A))

    def pi(self, x):
        return x[1][0]

    def chi(self, x):
        return self.f.add[x[1][0]][x[2][1]]

    def s(self, x):
        f, r = self.f, self.ring
        A = list(r.one)
        A[1] = f.neg[f.mul[x][x]]
        B = (x,) + (0,)*(self.n-1)
        C = (0, f.neg[x]) + (0,)*(self.n-2)
        return self.canonical((tuple(A), B, C, r.one))

    def z(self, x):
        r, f = self.ring, self.f
        if self.even:
            A, D = list(r.one), list(r.one)
            A[-1], D[-1] = x, f.neg[x]
            return tuple(A), r.zero, r.zero, tuple(D)
        B = (0,)*(self.n-1)+(x,)
        return r.one, B, r.zero, r.one


def matvec(f, A, x):
    return tuple(f.total(f.mul[a][b] for a, b in zip(row, x)) for row in A)


def matmul(f, A, B):
    return tuple(tuple(f.total(f.mul[a][b] for a, b in zip(row, col))
                       for col in zip(*B)) for row in A)


class WengerGroup:
    """A valid triangular action for P_i+L_i=x y^i, i=1,...,m."""
    def __init__(self, f, m):
        self.f, self.m, self.ell = f, m, m+1
        self.T = tuple(tuple(tuple(f.mul[comb(i, j) % f.p][f.power(a, i-j)]
                                    if j <= i else 0 for j in range(1, m+1))
                              for i in range(1, m+1)) for a in range(f.q))
        self.v = tuple(tuple(f.power(a, i) for i in range(1, m+1))
                       for a in range(f.q))
        self.identity = (0, (0,)*m)
        self.elements = tuple((a, c) for a in range(f.q)
                              for c in product(range(f.q), repeat=m))
        self.index = {g: i for i, g in enumerate(self.elements)}
        self.curve = tuple((a, tuple(f.neg[f.mul[a][x]] for x in self.v[a]))
                           for a in range(f.q))
        self.central = tuple((0, (0,)*(m-1)+(x,)) for x in range(f.q))

    @lru_cache(None)
    def multiply(self, x, y):
        f = self.f
        a, c = x
        b, d = y
        td = matvec(f, self.T[a], d)
        return f.add[a][b], tuple(f.sub(f.add[c[i]][td[i]], f.mul[b][self.v[a][i]])
                                 for i in range(self.m))

    @lru_cache(None)
    def inverse(self, x):
        f = self.f
        a, c = x
        b = f.neg[a]
        value = tuple(f.add[f.neg[c[i]]][f.mul[b][self.v[a][i]]]
                      for i in range(self.m))
        return b, matvec(f, self.T[b], value)

    def pi(self, x):
        return x[0]

    def point(self, x):
        return self.f.neg[x[0]], x[1]

    def line(self, x):
        a, c = x
        return a, tuple(self.f.sub(self.f.neg[self.f.mul[a][v]], d)
                        for v, d in zip(self.v[a], c))

    def validate_action(self):
        f, m = self.f, self.m
        for a, b in product(range(f.q), repeat=2):
            ab = f.add[a][b]
            require(matmul(f, self.T[a], self.T[b]) == self.T[ab],
                    "Wenger triangular representation")
            require(tuple(f.add[x][y] for x, y in
                          zip(self.v[a], matvec(f, self.T[a], self.v[b]))) == self.v[ab],
                    "Wenger translation identity")
        require(len({self.point(g) for g in self.elements}) == len(self.elements),
                "Wenger regular point action")
        require(len({self.line(g) for g in self.elements}) == len(self.elements),
                "Wenger regular line action")
        original = set()
        for g in self.elements:
            x, P = self.point(g)
            left = self.index[self.inverse(g)]
            for y in range(f.q):
                L = tuple(f.sub(f.mul[x][z], p) for z, p in zip(self.v[y], P))
                right = (y, tuple(f.sub(f.neg[f.mul[y][z]], l)
                                  for z, l in zip(self.v[y], L)))
                original.add((left, self.index[right]))
        return original


def group_graph(g):
    size = len(g.elements)
    adj = [set() for _ in range(2*size)]
    for i, x in enumerate(g.elements):
        for s in g.curve:
            y = g.multiply(g.inverse(x), s)
            require(y in g.index, "Closure in the group graph")
            j = size+g.index[y]
            adj[i].add(j)
            adj[j].add(i)
    require(all(len(row) == g.f.q for row in adj), "Bipartite degree")
    return tuple(tuple(sorted(row)) for row in adj)


def cycles_through(neighbors, root, length, first_only=False):
    """Meet two internally disjoint simple half-paths; length is exact."""
    require(length >= 4 and length % 2 == 0, "Even cycle length")
    buckets = defaultdict(list)
    half = length//2
    def visit(path, used):
        if len(path) == half+1:
            buckets[path[-1]].append(frozenset(path[1:-1]))
            return
        for nxt in neighbors(path[-1]):
            if nxt not in used:
                visit(path+(nxt,), used | {nxt})
    visit((root,), {root})
    count = 0
    for paths in buckets.values():
        for i, p in enumerate(paths):
            for q in paths[i+1:]:
                if p.isdisjoint(q):
                    count += 1
                    if first_only:
                        return count
    return count


def has_cycle(adj, length):
    return any(cycles_through(lambda x: adj[x], v, length, True)
               for v in range(len(adj)) if len(adj[v]) >= 2)


def validate_group(g):
    f = g.f
    require(len(g.index) == len(g.elements) and g.identity in g.index, "Group enumeration")
    require(len(set(g.central)) == f.q and g.central[0] == g.identity, "Central subgroup order")
    require(all(s in g.index for s in g.curve), "Curve containment")
    for x in g.elements:
        require(g.multiply(x, g.inverse(x)) == g.identity and
                g.multiply(g.inverse(x), x) == g.identity, "Group inverse")
    require(tuple(g.pi(s) for s in g.curve) == tuple(range(f.q)), "Curve projection")
    for z in g.central:
        require(z in g.index and g.pi(z) == 0, "Central subgroup containment")
        for x in g.elements:
            require(g.multiply(z, x) == g.multiply(x, z), "Centrality")
    for a, b in product(range(f.q), repeat=2):
        require(g.multiply(g.central[a], g.central[b]) == g.central[f.add[a][b]],
                "Central additive law")
    # Exhaustive small groups; curve and center partners in the larger groups.
    partners = g.elements if len(g.elements) <= 64 else g.curve+g.central
    for x in g.elements:
        for y in partners:
            require(g.multiply(x, y) in g.index, "Group closure")
            require(g.pi(g.multiply(x, y)) == f.add[g.pi(x)][g.pi(y)],
                    "Projection homomorphism")
    if len(g.elements) <= 27:
        for x, y, z in product(g.elements, repeat=3):
            require(g.multiply(g.multiply(x, y), z) == g.multiply(x, g.multiply(y, z)),
                    "Group associativity")


def product_hypergraph(g, uniformity):
    n = len(g.elements)
    edges = set()
    for first in product(range(n), repeat=uniformity-1):
        value = g.identity
        for i in first:
            value = g.multiply(value, g.elements[i])
        for s in g.curve:
            last = g.index[g.multiply(g.inverse(value), s)]
            edges.add(tuple(i*n+x for i, x in enumerate(first+(last,))))
    require(len(edges) == g.f.q*n**(uniformity-1), "Product edge count")
    return edges


def ordinary_links(edges, n, uniformity, length):
    links = defaultdict(set)
    for edge in edges:
        for apex in combinations(edge, uniformity-2):
            rest = tuple(x for x in edge if x not in apex)
            links[apex].add(rest)
    checked = 0
    for apex in combinations(range(n), uniformity-2):
        adj = [set() for _ in range(n)]
        for a, b in links[apex]:
            adj[a].add(b)
            adj[b].add(a)
        require(not has_cycle(adj, length), "An ordinary link contains the forbidden cycle")
        checked += 1
    return checked


def validate_links(g, uniformity):
    size = len(g.elements)
    edges = product_hypergraph(g, uniformity)
    count = ordinary_links(edges, size*uniformity, uniformity, 2*g.ell)
    base = set(g.curve)
    for apex in combinations(range(size*uniformity), uniformity-2):
        roles = [v//size for v in apex]
        if len(set(roles)) < len(roles):
            require(not any(set(apex) <= set(edge) for edge in edges), "Repeated-role link")
            continue
        fixed = {v//size: g.elements[v % size] for v in apex}
        left, right = [i for i in range(uniformity) if i not in fixed]
        def partial(start, stop):
            value = g.identity
            for role in range(start, stop):
                value = g.multiply(value, fixed[role])
            return value
        A, B, C = partial(0, left), partial(left+1, right), partial(right+1, uniformity)
        xs = [g.multiply(g.multiply(A, x), B) for x in g.elements]
        ys = [g.multiply(y, C) for y in g.elements]
        require(len(set(xs)) == size and len(set(ys)) == size, "Link maps are bijective")
        for i, j in product(range(size), repeat=2):
            edge = tuple(role*size+(i if role == left else j) if role not in fixed
                         else role*size+g.index[fixed[role]] for role in range(uniformity))
            require((edge in edges) == (g.multiply(xs[i], ys[j]) in base), "Link isomorphism")
    return len(edges), count


class TwistedGraph:
    """Original seven incidence equations, independent of the group model."""
    def __init__(self, p):
        self.p = p

    def line(self, point, m):
        p = self.p
        x, y, a, b, c, d, e, h = point
        L = (x*m-y) % p
        M = (x*L-a) % p
        N = (x*M-b) % p
        C = (x*N-c) % p
        K = (y*M-2*a*L+b*m-d) % p
        E = (x*K+y*N-3*b*L+2*c*m-e) % p
        H = (2*y*K-3*d*L+e*m-h) % p
        return m, L, M, N, C, K, E, H

    def point(self, line, x):
        p = self.p
        m, L, M, N, C, K, E, H = line
        y, a, b, c = (x*m-L) % p, (x*L-M) % p, (x*M-N) % p, (x*N-C) % p
        d = (y*M-2*a*L+b*m-K) % p
        e = (x*K+y*N-3*b*L+2*c*m-E) % p
        h = (2*y*K-3*d*L+e*m-H) % p
        return x, y, a, b, c, d, e, h

    @lru_cache(None)
    def neighbors(self, vertex):
        side, value = vertex
        return tuple((1, self.line(value, m)) for m in range(self.p)) if side == 0 else \
            tuple((0, self.point(value, x)) for x in range(self.p))


def poly_product(a, b, p):
    out = defaultdict(int)
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            out[i+k, j+l] = (out[i+k, j+l]+x*y) % p
    return {key: value for key, value in out.items() if value}


def poly_power(a, n, p):
    out = {(0, 0): 1}
    for _ in range(n):
        out = poly_product(out, a, p)
    return out


class TwistedGroup:
    monomials = ((0, 1), (1, 1), (2, 1), (0, 2), (1, 2), (0, 3))

    def __init__(self, p):
        self.p, self.data = p, {}
        self.f = Field(p, (0, 1))
        self.identity = (0, 0, (0,)*6)
        for a, b in product(range(p), repeat=2):
            X = {(1, 0): 1, (0, 0): a}
            Y = {(0, 1): 1, (1, 0): a, (0, 0): b}
            M, H = [], []
            for i, j in self.monomials:
                value = poly_product(poly_power(X, i, p), poly_power(Y, j, p), p)
                M.append(tuple(value.pop(key, 0) for key in self.monomials))
                require(all(y == 0 for x, y in value), "Polynomial basis closure")
                H.append((0,)+tuple(value.get((h, 0), 0)*pow(h+1, -1, p) % p
                                    for h in range(4)))
            self.data[a, b] = tuple(M), tuple(H)
        self.curve = tuple((a, a*a % p, self.vneg(self.H(a, a*a % p, -a)))
                           for a in range(p))

    def vadd(self, *rows):
        return tuple(sum(values) % self.p for values in zip(*rows))

    def vneg(self, row):
        return tuple(-x % self.p for x in row)

    def H(self, a, b, x):
        return tuple(sum(c*pow(x, j, self.p) for j, c in enumerate(row)) % self.p
                     for row in self.data[a % self.p, b % self.p][1])

    def integral(self, m, beta, x):
        p = self.p
        return tuple(sum(comb(j, h)*pow(m, h, p)*pow(beta, j-h, p)*
                         pow(x, i+h+1, p)*pow(i+h+1, -1, p)
                         for h in range(j+1)) % p for i, j in self.monomials)

    def multiply(self, g, h):
        a, b, c = g
        x, y, z = h
        M = self.data[a, b][0]
        return ((a+x) % self.p, (b+y+a*x) % self.p,
                self.vadd(matvec(self.f, M, z), c, self.H(a, b, x)))

    def inverse(self, g):
        a, b, c = g
        x, y = -a % self.p, (a*a-b) % self.p
        value = self.vadd(c, self.H(a, b, -a))
        return x, y, self.vneg(matvec(self.f, self.data[x, y][0], value))

    def original_point(self, x, y, W):
        p = self.p
        a = (x*y-2*W[0]) % p
        b = (2*x*x*y-a*x-6*W[1]) % p
        c = (3*x**3*y-a*x*x-b*x-12*W[2]) % p
        d = (2*x*y*y-2*a*y-6*W[3]) % p
        e = (6*x*x*y*y-4*a*x*y-2*b*y-d*x-24*W[4]) % p
        h = (6*x*y**3-6*a*y*y-3*d*y-24*W[5]) % p
        return x, y, a, b, c, d, e, h

    def validate(self):
        p, f = self.p, self.f
        for a, b in product(range(p), repeat=2):
            M, H = self.data[a, b]
            require(all(M[i][i] == 1 and all(M[i][j] == 0 for j in range(i+1, 6))
                        for i in range(6)), "Triangular group matrix")
            require(tuple(row[5] for row in M) == (0, 0, 0, 0, 0, 1),
                    "Central final coordinate")
            for x, y in product(range(p), repeat=2):
                MM, HH = self.data[x, y]
                target = self.data[(a+x) % p, (b+y+a*x) % p]
                require(matmul(f, M, MM) == target[0], "Matrix representation law")
                for i, degree in product(range(6), range(5)):
                    left = sum(M[i][j]*HH[j][degree] for j in range(6))
                    left += sum(H[i][j]*comb(j, degree)*pow(x, j-degree, p)
                                for j in range(degree, 5))
                    right = target[1][i][degree] + (self.H(a, b, x)[i] if degree == 0 else 0)
                    require((left-right) % p == 0, "Primitive composition identity")
        graph = TwistedGraph(p)
        shifts = [(0,)*6]+[tuple(int(i == j) for i in range(6)) for j in range(6)]
        S = set(self.curve)
        for a, b, c in product(range(p), range(p), shifts):
            g = (a, b, c)
            require(self.multiply(g, self.inverse(g)) == self.identity, "Group inverse")
            # Recover a line from its reference-line image.
            slope, beta, V = a, (b-a*a) % p, self.vadd(self.H(a, b, -a), c)
            recovered = (slope, (beta+slope*slope) % p,
                         self.vadd(V, self.vneg(self.H(a, b, -a))))
            require(recovered == g, "Regular line parametrization")
            point = (a, b, c)
            left = self.inverse(point)
            for slope in range(p):
                beta = (b-slope*a) % p
                V = self.vadd(c, self.vneg(self.integral(slope, beta, a)))
                right_b = (beta+slope*slope) % p
                right = (slope, right_b,
                         self.vadd(V, self.vneg(self.H(slope, right_b, -slope))))
                require(self.multiply(left, right) in S, "Incidence implies group product")
                wrong_b = (right_b+1) % p
                wrong = (slope, wrong_b,
                         self.vadd(V, self.vneg(self.H(slope, wrong_b, -slope))))
                require(self.multiply(left, wrong) not in S, "Nonincidence implies nonmembership")
        for slope, beta, x, V in product(range(p), range(p), range(p), shifts):
            W = self.vadd(V, self.integral(slope, beta, x))
            po = self.original_point(x, (slope*x+beta) % p, W)
            reference = self.original_point(0, beta, V)
            require(graph.line(po, slope) == graph.line(reference, slope),
                    "Original incidence and integral coordinates disagree")
        for a, b, slope, beta, x in product(range(p), repeat=5):
            M = self.data[a, b][0]
            W = self.integral(slope, beta, x)
            image = self.vadd(matvec(f, M, W), self.H(a, b, x))
            new_m = (slope+a) % p
            new_b = (beta+b-a*new_m) % p
            new_V = self.vadd(matvec(f, M, self.integral(slope, beta, -a)),
                             self.H(a, b, -a))
            require(image == self.vadd(new_V, self.integral(new_m, new_b, x+a)),
                    "The point map does not carry a line to a line")
        require(len({s[0] for s in self.curve}) == p, "Curve projection")
        return graph


def validate_ambient(f, ell):
    """Check the kernel and its additive character in the full small ambient group."""
    g = MatrixGroup(f, ell)
    r = g.ring
    ambient = []
    for aa in product(range(f.q), repeat=r.n-1):
        A = (1,)+aa
        for bb in product(range(f.q), repeat=r.n-int(g.even)):
            B = bb+((0,) if g.even else ())
            for cc in product(range(f.q), repeat=r.n-1):
                C = (0,)+cc
                D = r.mul(r.add(r.one, r.mul(B, C)), r.inv(A))
                ambient.append((A, B, C, D))
    expected = f.q**(3*r.n-2-int(g.even))
    require(len(ambient) == expected, "Ambient group order")
    require({x for x in ambient if g.chi(x) == 0} == set(g.elements), "Character kernel")
    members = set(ambient)
    for x, y in product(ambient, repeat=2):
        xy = g.multiply(x, y)
        require(xy in members, "Ambient quotient closure")
        require(g.chi(xy) == f.add[g.chi(x)][g.chi(y)], "Ambient additive character")
    for x in ambient:
        A, B, C, D = x
        require(r.add(r.mul(A, D), r.neg(r.mul(B, C))) == r.one,
                "Ambient determinant one")
    return len(ambient)


def validate_trace():
    """Compute word coefficients directly, without the graph enumeration."""
    words = 0
    for p, max_h in ((2, 5), (3, 4), (5, 2)):
        f = Field(p, (0, 1))
        for h in range(1, max_h+1):
            r = Ring(f, 2*h+2)
            def mm(x, y):
                A, B, C, D = x
                E, F, G, H = y
                return (r.add(r.mul(A, E), r.mul(B, G)),
                        r.add(r.mul(A, F), r.mul(B, H)),
                        r.add(r.mul(C, E), r.mul(D, G)),
                        r.add(r.mul(C, F), r.mul(D, H)))
            for values in product(range(1, p), repeat=2*h):
                M = (r.one, r.zero, r.zero, r.one)
                leading = 1
                for a, b in zip(values[::2], values[1::2]):
                    upper = (a,)+(0,)*(r.n-1)
                    lower = (0, b)+(0,)*(r.n-2)
                    M = mm(mm(M, (r.one, upper, r.zero, r.one)),
                           (r.one, r.zero, lower, r.one))
                    leading = f.mul[leading][f.mul[a][b]]
                trace = r.add(M[0], M[3])
                require(trace[h] == leading and not any(trace[h+1:]),
                        "Leading trace coefficient of an alternating word")
                shifted = (r.add(M[0], r.neg(r.one)), M[1], M[2],
                           r.add(M[3], r.neg(r.one)))
                determinant = r.add(r.mul(shifted[0], shifted[3]),
                                    r.neg(r.mul(shifted[1], shifted[2])))
                trace_minus_two = r.add(trace, r.neg(r.add(r.one, r.one)))
                require(trace_minus_two == r.neg(determinant), "Trace determinant identity")
                words += 1
    return words


def central_coordinates(g):
    """Return a section, translated-curve indices, and their central targets."""
    Z = g.central
    cosets, where = [], {}
    for x in g.elements:
        if x not in where:
            number = len(cosets)
            cosets.append(x)
            for z in Z:
                where[g.multiply(x, z)] = number
    require(len(where) == len(g.elements), "Central cosets partition the group")
    nuclei = [x for x in cosets if g.pi(x) == 0]
    targets = {}
    for index, nu in enumerate(nuclei):
        for s in g.curve:
            for alpha, z in enumerate(Z):
                x = g.multiply(g.multiply(s, nu), z)
                require(x not in targets, "The translated curve cosets overlap")
                targets[x] = (index, g.f.neg[alpha])
    require(len(targets) == len(g.elements), "The translated curve cosets cover")
    return cosets, nuclei, targets


def validate_quotient_transfer(g, uniformity=3):
    """All quotient tuples and all central labels in the specified small group."""
    cosets, nuclei, targets = central_coordinates(g)
    Z = g.central
    tested = 0
    for us in product(cosets, repeat=uniformity):
        base = g.identity
        for x in us:
            base = g.multiply(base, x)
        index, T = targets[base]
        nu = nuclei[index]
        translated = {g.multiply(s, nu) for s in g.curve}
        for alphas in product(range(g.f.q), repeat=uniformity):
            xs = [g.multiply(u, Z[a]) for u, a in zip(us, alphas)]
            value = g.identity
            for x in xs:
                value = g.multiply(value, x)
            require((value in translated) == (g.f.total(alphas) == T),
                    "Central labels and the affine sum equation disagree")
            value = g.identity
            for x in xs[:-1]:
                value = g.multiply(value, x)
            value = g.multiply(value, g.multiply(xs[-1], g.inverse(nu)))
            require((value in set(g.curve)) == (g.f.total(alphas) == T),
                    "Right translation does not recover the ordered product model")
            tested += 1
    return tested


def liu_hypergraph(f, ell, uniformity):
    """Build the ordered coordinate model directly from its displayed equations."""
    vertices = tuple(product(range(f.q), repeat=ell))
    index = {v: i for i, v in enumerate(vertices)}
    size = len(vertices)
    edges = set()
    for us in product(range(f.q), repeat=uniformity):
        target = tuple(f.total(f.mul[us[i]][f.power(us[j], d-1)]
                               for i in range(uniformity) for j in range(i+1, uniformity))
                       for d in range(2, ell+1))
        for first in product(range(size//f.q), repeat=uniformity-1):
            labels = [vertices[a][1:] for a in first]
            # The enumeration above has a zero first coordinate and lists every label.
            last = tuple(f.sub(target[d], f.total(row[d] for row in labels))
                         for d in range(ell-1))
            edge = tuple(i*size+index[(us[i],)+(labels[i] if i < uniformity-1 else last)]
                         for i in range(uniformity))
            edges.add(edge)
    require(len(edges) == f.q**(uniformity+(ell-1)*(uniformity-1)),
            "Coordinate-model edge count")
    return edges, size*uniformity


class OrdinaryCover:
    """An exhaustive characteristic-two example of the ordinary-colour transfer."""
    def __init__(self):
        self.f = Field(2, (1, 1, 1))
        self.vertices = tuple(product(range(4), repeat=2))
        self.triples = tuple(combinations(range(16), 3))
        self.group = WengerGroup(self.f, 1)
        self.S = set(self.group.curve)
        for us in product(range(4), repeat=3):
            T = self.target(us)
            for alphas in product(range(4), repeat=3):
                value = self.group.identity
                for u, a in zip(us, alphas):
                    value = self.group.multiply(value, (u, (self.f.add[a][self.f.mul[u][u]],)))
                require((value in self.S) == (self.f.total(alphas) == T),
                        "The small ordinary model is not the group model")

    def coordinates(self, vertex, theta):
        u, alpha = self.vertices[vertex]
        return self.f.add[u][self.f.mul[theta][alpha]], alpha

    def target(self, us):
        return self.f.total(self.f.mul[us[i]][us[j]]
                            for i in range(3) for j in range(i+1, 3))

    @staticmethod
    def bit(u, h):
        return (u >> h) & 1

    def signature(self, u, blocks):
        return tuple(c*self.bit(u, h) for h, i, k, d, c in blocks)

    def shifted(self, u, alpha, role, blocks, omit_d=False):
        for j, (h, i, k, d, c) in enumerate(blocks):
            change = 0
            if role == i:
                change ^= c*self.bit(u, h)
                if not omit_d:
                    change ^= d
            if role == k:
                change ^= c*self.bit(u, h)
            alpha ^= change << j
        return alpha

    def contains(self, triple, color, omit_d=False):
        theta, blocks, signatures = color
        ordered = [None]*3
        for vertex in triple:
            u, alpha = self.coordinates(vertex, theta)
            signature = self.signature(u, blocks)
            if signature not in signatures:
                return False
            role = signatures.index(signature)
            if ordered[role] is not None:
                return False
            ordered[role] = (u, self.shifted(u, alpha, role, blocks, omit_d))
        if any(x is None for x in ordered):
            return False
        return self.f.total(x[1] for x in ordered) == self.target([x[0] for x in ordered])

    def construct(self, triple):
        theta = next(t for t in range(4)
                     if len({self.coordinates(v, t)[0] for v in triple}) == 3)
        points = [self.coordinates(v, theta) for v in triple]
        us = [x[0] for x in points]
        R = self.f.sub(self.target(us), self.f.total(x[1] for x in points))
        blocks = []
        for j in range(2):
            signatures = [self.signature(u, blocks) for u in us]
            pairs = [(i, k) for i, k in combinations(range(3), 2)
                     if signatures[i] == signatures[k]]
            i, k = pairs[0] if pairs else (0, 1)
            h = next(h for h in range(2) if self.bit(us[i], h) != self.bit(us[k], h))
            blocks.append((h, i, k, ((R >> j) & 1) ^ 1, 1))
        blocks = tuple(blocks)
        signatures = tuple(self.signature(u, blocks) for u in us)
        require(len(set(signatures)) == 3, "Constructed role signatures collide")
        return theta, blocks, signatures

    def validate(self):
        witnesses = [self.construct(triple) for triple in self.triples]
        require(all(self.contains(t, c) for t, c in zip(self.triples, witnesses)),
                "The deterministic colour assignment misses a triple")
        require(any(not self.contains(t, c, True) for t, c in zip(self.triples, witnesses)),
                "Omitting the correction scalar was not detected")
        all_signatures = tuple(permutations(tuple(product(range(2), repeat=2)), 3))
        blocks = tuple((h, i, k, d, c) for h in range(2)
                       for i, k in permutations(range(3), 2) for d, c in product(range(2), repeat=2))
        palette = nonempty = checked_links = 0
        covered, checked_classes, classes = set(), set(), {}
        for theta, b0, b1 in product(range(4), blocks, blocks):
            bs = b0, b1
            inverse_signature = {self.signature(u, bs): u for u in range(4)}
            if len(inverse_signature) < 3:
                palette += len(all_signatures)
                continue
            require(len(inverse_signature) == 4, "The signature map must be bijective")
            coordinates = [self.coordinates(v, theta) for v in range(16)]
            fibres = {sig: [v for v, (u, alpha) in enumerate(coordinates)
                            if u == inverse_signature[sig]] for sig in inverse_signature}
            for signatures in all_signatures:
                palette += 1
                color = theta, bs, signatures
                roles = [fibres[sig] for sig in signatures]
                us = [inverse_signature[sig] for sig in signatures]
                offsets = [self.shifted(u, 0, i, bs) for i, u in enumerate(us)]
                require(all(len(role) == 4 for role in roles), "Role-fibre size")
                for role, vertices in enumerate(roles):
                    images = [(coordinates[v][0], self.shifted(*coordinates[v], role, bs))
                              for v in vertices]
                    require(len(set(images)) == len(images), "Role map is not injective")
                    require(all(y == self.f.add[coordinates[v][1]][offsets[role]]
                                for v, (u, y) in zip(vertices, images)), "Label map translation")
                # In this example the target is symmetric and each role fixes u.
                # Thus the following key specifies the entire ordinary class.
                rhs = self.f.add[self.target(us)][self.f.total(offsets)]
                key = theta, tuple(sorted(us)), rhs
                require(self.target(us) == self.target(sorted(us)), "Symmetric quadratic target")
                if key not in classes:
                    edges = set()
                    for vertices in product(*roles):
                        ordered = [coordinates[v] for v in vertices]
                        labels = [self.shifted(u, alpha, i, bs)
                                  for i, (u, alpha) in enumerate(ordered)]
                        if self.f.total(labels) == self.target([u for u, alpha in ordered]):
                            edges.add(tuple(sorted(vertices)))
                    require(len(edges) == 16, "Full colour-class size")
                    require(all(self.contains(t, color) == (t in edges) for t in self.triples),
                            "A full class disagrees with the ordinary colour predicate")
                    classes[key] = edges
                    frozen = frozenset(edges)
                    if frozen not in checked_classes:
                        checked_links += ordinary_links(edges, 16, 3, 4)
                        checked_classes.add(frozen)
                covered.update(classes[key])
                nonempty += 1
        require(palette == 221184 and nonempty == 27648, "Exhaustive palette count")
        require(covered == set(self.triples), "The complete palette does not cover every triple")
        require(len(checked_classes) == 64 and checked_links == 1024, "Full-class comparison count")
        return palette, nonempty, len(checked_classes), checked_links


class OrderedCover(OrdinaryCover):
    """An additional nonsymmetric target in a noncommutative group."""
    def __init__(self):
        self.f = Field(2, (1, 1, 1))
        self.group = MatrixGroup(self.f, 3)
        self.section, self.nuclei, self.targets = central_coordinates(self.group)
        self.vertices = tuple(product(range(16), range(4)))
        subset = [4*u+a for u in (0, 1, 4, 5) for a in range(4)]
        self.triples = tuple(combinations(subset, 3))

    def coordinates(self, vertex, theta):
        u, alpha = self.vertices[vertex]
        a, b = divmod(u, 4)
        x, y = divmod(theta, 4)
        return (4*self.f.add[a][self.f.mul[x][alpha]]+
                self.f.add[b][self.f.mul[y][alpha]], alpha)

    @lru_cache(None)
    def target(self, us):
        value = self.group.identity
        for u in us:
            value = self.group.multiply(value, self.section[u])
        return self.targets[value]

    def construct(self, triple):
        theta = next(t for t in range(16)
                     if len({self.coordinates(v, t)[0] for v in triple}) == 3)
        points = [self.coordinates(v, theta) for v in triple]
        us = [x[0] for x in points]
        index, T = self.target(tuple(us))
        R = self.f.sub(T, self.f.total(x[1] for x in points))
        blocks = []
        for j in range(2):
            signatures = [self.signature(u, blocks) for u in us]
            pairs = [(i, k) for i, k in combinations(range(3), 2)
                     if signatures[i] == signatures[k]]
            i, k = pairs[0] if pairs else (0, 1)
            h = next(h for h in range(4) if self.bit(us[i], h) != self.bit(us[k], h))
            blocks.append((h, i, k, ((R >> j) & 1) ^ 1, 1))
        blocks = tuple(blocks)
        return theta, index, blocks, tuple(self.signature(u, blocks) for u in us)

    def contains(self, triple, color):
        theta, index, blocks, signatures = color
        require(len(set(signatures)) == 3, "Ordered role signatures collide")
        ordered = [None]*3
        for vertex in triple:
            u, alpha = self.coordinates(vertex, theta)
            sig = self.signature(u, blocks)
            if sig not in signatures:
                return False
            role = signatures.index(sig)
            if ordered[role] is not None:
                return False
            ordered[role] = (u, self.shifted(u, alpha, role, blocks))
        if None in ordered:
            return False
        actual_index, T = self.target(tuple(x[0] for x in ordered))
        return actual_index == index and self.f.total(x[1] for x in ordered) == T

    def validate(self):
        witnesses = [self.construct(t) for t in self.triples]
        require(all(self.contains(t, c) for t, c in zip(self.triples, witnesses)),
                "The nonsymmetric transfer misses a selected triple")
        require(any(self.target(us) != self.target(us[::-1])
                    for us in product(range(16), repeat=3)), "The extra target must depend on order")
        colors = list(dict.fromkeys(witnesses))[:3]
        require(len(colors) == 3, "Three distinct ordered-target colors")
        order_sensitive = False
        for color in colors:
            theta, index, blocks, signatures = color
            roles = [[v for v in range(64)
                      if self.signature(self.coordinates(v, theta)[0], blocks) == sig]
                     for sig in signatures]
            require(all(len(role) == 16 for role in roles), "Ordered role fibres")
            translated = {self.group.multiply(s, self.nuclei[index]) for s in self.group.curve}
            edges = set()
            for vertices in product(*roles):
                images = [self.coordinates(v, theta) for v in vertices]
                images = [(u, self.shifted(u, a, i, blocks))
                          for i, (u, a) in enumerate(images)]
                value = self.group.identity
                for u, a in images:
                    x = self.group.multiply(self.section[u], self.group.central[a])
                    value = self.group.multiply(value, x)
                expected = value in translated
                triple = tuple(sorted(vertices))
                require(self.contains(triple, color) == expected,
                        "The full ordered class differs from the translated group model")
                if expected:
                    edges.add(triple)
                    us = tuple(u for u, a in images)
                    order_sensitive |= self.target(us) != self.target(tuple(sorted(us)))
            require(len(edges) > 0, "Nonempty ordered-target full class")
            ordinary_links(edges, 64, 3, 6)
        require(order_sensitive, "The tested classes must detect sorting the ordered target")
        return len(self.triples), len(colors), 64*len(colors)


def negative_controls(fields):
    f = fields[3]
    w = WengerGroup(f, 2)
    x, y = (1, (0, 0)), (0, (1, 0))
    wrong = (1, (1, 0))
    require(w.multiply(x, y) != wrong, "The triangular action must be nontrivial")
    bad = WengerGroup(f, 2)
    bad.multiply = lambda x, y: (f.add[x[0]][y[0]],
        tuple(f.sub(f.add[c][d], f.mul[y[0]][v])
              for c, d, v in zip(x[1], y[1], bad.v[x[0]])))
    reject(lambda: validate_group(bad), "Wenger coordinate action")
    bad_center = WengerGroup(f, 2)
    bad_center.central = tuple((0, (a, 0)) for a in range(3))
    reject(lambda: validate_group(bad_center), "Wenger central coordinate")
    g = MatrixGroup(f, 3)
    s = list(g.s(1))
    s[2] = (0, 1)
    g.curve = (g.curve[0], tuple(s), g.curve[2])
    reject(lambda: validate_group(g), "Matrix curve sign")
    tw = TwistedGroup(5)
    reject(lambda: require(matvec(tw.f, tw.data[1, 0][0], (1, 0, 0, 0, 0, 0)) ==
                           (1, 0, 0, 0, 0, 0), "Wrong central coordinate"),
           "Integral-model central coordinate")
    reject(lambda: require(all(not any(c) for c in tw.data[1, 1][1]),
                           "The primitive correction cannot be omitted"),
           "Integral-model affine correction")
    for ell in (2, 3, 4, 5, 6, 7):
        adj = [set(range(ell, 2*ell)) for _ in range(ell)] + \
              [set(range(ell)) for _ in range(ell)]
        require(has_cycle(adj, 2*ell), "The exact-cycle detector missed a complete bipartite graph")
        if ell <= 4:
            require(cycles_through(lambda x: adj[x], 0, 2*ell) ==
                    factorial(ell)*factorial(ell-1)//2, "Complete bipartite cycle count")
    reject(lambda: ordinary_links(set(combinations(range(5), 3)), 5, 3, 4),
           "An ordinary complete hypergraph has a forbidden suspension")
    require(cycles_through(TwistedGraph(3).neighbors, (0, (0,)*8), 14, True) > 0,
            "The excluded characteristic must expose a fourteen-cycle")


def main():
    if not __debug__:
        raise VerificationError("Optimized execution is unsupported; run python3 verify.py without -O")
    if len(sys.argv) != 1:
        raise VerificationError("Usage: python3 verify.py")
    fields = {2: Field(2, (0, 1)), 3: Field(3, (0, 1)),
              4: Field(2, (1, 1, 1)), 5: Field(5, (0, 1)),
              7: Field(7, (0, 1)), 8: Field(2, (1, 1, 0, 1)),
              9: Field(3, (1, 0, 1))}
    for f in fields.values():
        f.validate()
    print("PASS finite fields: orders 2, 3, 4, 5, 7, 8, 9", flush=True)
    print("PASS alternating-word trace coefficients:", validate_trace(), "words", flush=True)
    for q, ell in ((2, 2), (3, 3), (2, 4)):
        order = validate_ambient(fields[q], ell)
        print("PASS ambient character/kernel: q=%d, ell=%d, ambient order=%d" %
              (q, ell, order), flush=True)
    groups = {}
    for q, ell in ((2, 2), (3, 2), (3, 3), (3, 4), (4, 4), (2, 5), (2, 6), (8, 2), (9, 3)):
        g = MatrixGroup(fields[q], ell)
        validate_group(g)
        adj = group_graph(g)
        require(all(not cycles_through(lambda x: adj[x], 0, length, True)
                    for length in range(4, 2*ell+1, 2)),
                "The matrix group graph contains a cycle of a forbidden length")
        groups[q, ell] = g
        print("PASS matrix group: q=%d, ell=%d, order=%d, C4 through C%d absent" %
              (q, ell, len(g.elements), 2*ell), flush=True)
    for q, m in ((3, 1), (3, 2), (4, 4)):
        g = WengerGroup(fields[q], m)
        validate_group(g)
        adj = group_graph(g)
        original = g.validate_action()
        actual = {(i, j-len(g.elements)) for i in range(len(g.elements)) for j in adj[i]}
        require(actual == original, "The Wenger incidence graph differs from the group graph")
        require(not cycles_through(lambda x: adj[x], 0, 2*g.ell, True),
                "The Wenger graph contains the forbidden cycle")
        if m == 4:
            require(cycles_through(lambda x: adj[x], 0, 8, True) > 0,
                    "The exact-length test must allow the shorter eight-cycle")
        print("PASS triangular group: q=%d, m=%d, order=%d, exact C%d absent" %
              (q, m, len(g.elements), 2*g.ell), flush=True)
    for p in (5, 7):
        graph = TwistedGroup(p).validate()
        require(all(not cycles_through(graph.neighbors, (0, (0,)*8), length, True)
                    for length in range(4, 12, 2)), "An integral graph has a cycle shorter than twelve")
        count12 = cycles_through(graph.neighbors, (0, (0,)*8), 12)
        count14 = cycles_through(graph.neighbors, (0, (0,)*8), 14)
        expected12 = p*(p-1)**2*(p*p-7*p+16)//2
        require(count12 == expected12 and count14 == 0, "Integral graph exact-cycle check")
        print("PASS integral group/action: p=%d; through zero C12=%d, C14=%d" %
              (p, count12, count14), flush=True)
    for q, ell, uniformity in ((2, 2, 3), (2, 2, 4), (2, 2, 5), (3, 3, 3)):
        edges, apexes = validate_links(groups[q, ell], uniformity)
        print("PASS ordered product: q=%d, ell=%d, r=%d; edges=%d, all %d ordinary apex sets" %
              (q, ell, uniformity, edges, apexes), flush=True)
    require(any(groups[3, 3].multiply(x, y) != groups[3, 3].multiply(y, x)
                for x, y in product(groups[3, 3].elements, repeat=2)),
            "At least one fully tested product model must be noncommutative")
    for ell, uniformity in ((2, 3), (2, 4), (3, 3), (3, 4), (5, 3)):
        edges, n = liu_hypergraph(fields[2], ell, uniformity)
        apexes = ordinary_links(edges, n, uniformity, 2*ell)
        print("PASS coordinate equations: ell=%d, r=%d; edges=%d, all %d ordinary apex sets" %
              (ell, uniformity, len(edges), apexes), flush=True)
    for q, ell in ((2, 2), (3, 3)):
        tested = validate_quotient_transfer(groups[q, ell])
        print("PASS central quotient transfer: q=%d, ell=%d; %d labelled tuples" %
              (q, ell, tested), flush=True)
    palette, nonempty, distinct, links = OrdinaryCover().validate()
    print("PASS ordinary cover: all 560 triples on 16 vertices; %d colors, %d nonempty" %
          (palette, nonempty), flush=True)
    print("PASS every full color class: %d distinct classes, all %d ordinary singleton links" %
          (distinct, links), flush=True)
    triples, colors, links = OrderedCover().validate()
    print("PASS nonsymmetric transfer: %d selected triples; %d full classes on 64 vertices, all %d links" %
          (triples, colors, links), flush=True)
    negative_controls(fields)
    print("PASS negative controls: action, center, sign, primitive, exact cycles, characteristic, correction",
          flush=True)
    print("All finite verification checks passed.")


if __name__ == "__main__":
    try:
        main()
    except VerificationError as exc:
        print("FAIL:", exc, file=sys.stderr)
        sys.exit(1)
