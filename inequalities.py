# Paper: Section 2; Definition 2.14, Table 1
"""Entropy inequalities, Bell values, the inequality of a list of demands, and graph models with their entropies. Integers throughout.

The n elements, the parties and the purifier, are numbered 0..n-1, and a set of elements is a bitmask. A set and its complement have the same entropy, and a term is stored as the smaller of the two masks. A core word is a bitmask over the core bits."""
from collections import deque, namedtuple
from itertools import combinations

if not __debug__:
    raise SystemExit('run without -O: the checks are assertions')

# the demand lambda >= level at a core word, for the function lambda = eps k_c + sigma h given as the triple (c, eps, sigma)
Demand = namedtuple('Demand', 'name word function level')


def bits(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]


def distance(z, y):
    return (z ^ y).bit_count()


def corner(function):
    """the corner at which the function is largest, in units of m: the coordinate r is 1 if an element with this function belongs to J_r"""
    c, eps, sigma = function
    k = {1: 0, 2: 0, c: eps}
    return (1 + k[1] - k[2]) // 2, (1 + k[1] + k[2]) // 2, (1 + sigma) // 2


def value(function, point):
    """the function at the point (h, k_1, k_2)"""
    c, eps, sigma = function
    return eps * point[c] + sigma * point[0]


class Inequality:
    """sum of q[X] S(X) >= 0 for n elements; the RHS terms are those with a negative coefficient"""

    def __init__(self, n, terms):
        """terms: pairs (set, coefficient); equal terms are collected and trivial ones dropped"""
        self.n = n
        q = {}
        for X, c in terms:
            X = self.split(X)
            q[X] = q.get(X, 0) + c
        self.q = {X: c for X, c in q.items() if X and c}
        self.lhs = {X: c for X, c in self.q.items() if c > 0}
        self.rhs = {X: -c for X, c in self.q.items() if c < 0}

    def split(self, X):
        return min(X, (1 << self.n) - 1 ^ X)

    def bell(self):
        """the Bell values of all pairs of elements"""
        return {(i, j): sum(c for X, c in self.q.items() if (X >> i ^ X >> j) & 1) for i, j in combinations(range(self.n), 2)}

    def sides(self, graph):
        """LHS and RHS on a graph model"""
        return tuple(sum(c * graph.entropy(X) for X, c in side.items()) for side in (self.lhs, self.rhs))

    def value(self, graph):
        lhs, rhs = self.sides(graph)
        return lhs - rhs


def rhs_sets(demands):
    """J_1, J_2, J_3 as sets of elements"""
    return [sum(1 << i for i, d in enumerate(demands) if corner(d.function)[r]) for r in range(3)]


def lhs_terms(demands, K, m):
    """the LHS of the inequality of the demands as a list: the K terms of the core bits, then the single elements"""
    assert m % 2 == 0 and all(2 * d.level <= m for d in demands)
    return [(sum(1 << i for i, d in enumerate(demands) if d.word >> b & 1), 1) for b in range(K)] + [(1 << i, 3 * m // 2 - d.level) for i, d in enumerate(demands)]


def inequality_of(demands, K, m):
    """the inequality of a list of demands, with one element for each demand"""
    return Inequality(len(demands), lhs_terms(demands, K, m) + [(J, -m) for J in rhs_sets(demands)])


class Graph:
    """graph model with integer weights: edges (x, y, weight), where the vertices 0..n-1 are the boundary vertices of the n elements and all others are bulk vertices"""

    def __init__(self, n, edges):
        self.n, self.edges = n, edges
        self.bulk = len({v for x, y, _ in edges for v in (x, y)} - set(range(n)))

    def entropy(self, X):
        """the entropy of the set X, by a maximum flow along shortest augmenting paths; the flow is compared with the weight of a cut"""
        residual = {v: {} for v in range(self.n)}
        for x, y, w in self.edges:
            for a, b in ((x, y), (y, x)):
                row = residual.setdefault(a, {})
                row[b] = row.get(b, 0) + w
        sources = bits(X)
        sinks = set(range(self.n)) - set(sources)
        flow = 0
        while True:
            parent = dict.fromkeys(sources)
            queue, end = deque(sources), None
            while queue and end is None:
                x = queue.popleft()
                for y, c in residual[x].items():
                    if c and y not in parent:
                        parent[y] = x
                        queue.append(y)
                        if y in sinks:
                            end = y
                            break
            if end is None:
                break
            path = []
            while parent[end] is not None:
                path.append((parent[end], end))
                end = parent[end]
            step = min(residual[x][y] for x, y in path)
            for x, y in path:
                residual[x][y] -= step
                residual[y][x] += step
            flow += step
        assert flow == sum(w for x, y, w in self.edges if (x in parent) != (y in parent))
        return flow
