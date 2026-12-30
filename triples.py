# Paper: Section 5; Lemmas 5.1 and 5.2, proof of Theorem 1.2(b)
"""Triples: an element is replaced by three elements at the neighboring corners. This moves the inequality of a machine into every pattern with three pairwise crossing splits. Two shapes of crossing splits occur, and each needs triples at other corners."""
from itertools import product

from example import GRAPH, parse
from gray_code import gray_code_machine
from inequalities import Graph, Inequality, bits, lhs_terms, rhs_sets
from rules import RULES, rule_machine

LABELS = set(product((0, 1), repeat=3))
# the corners at which elements are replaced, for each shape
FIRST = {c for c in LABELS if sum(c) % 2}
SECOND = {(0, 1, 1), (1, 0, 0)}


def label(J, i):
    """the corner of an element in units of m"""
    return tuple(X >> i & 1 for X in J)


def with_triples(n, lhs, J, m, corners):
    """replaces every element at one of the given corners in the inequality with n elements, the LHS terms lhs and the RHS m [S(J_1) + S(J_2) + S(J_3)]. Returns the new inequality, its sets J_r, and for each old element the list of the elements in its place"""
    places, size = [], 0
    for i in range(n):
        k = 3 if label(J, i) in corners else 1
        places.append(list(range(size, size + k)))
        size += k
    new = lambda X: sum(1 << e for i in bits(X) for e in places[i])
    triples = [p for p in places if len(p) == 3]
    J = [new(X) ^ sum(1 << p[r] for p in triples) for r, X in enumerate(J)]
    terms = [(new(X), c) for X, c in lhs] + [(1 << e, m) for p in triples for e in p]
    return Inequality(size, terms + [(X, -m) for X in J]), J, places


def attach_triples(G, places, J):
    """the graph model on which the new inequality fails if the old one, with the sets J, fails on G: the boundary vertex of a replaced element becomes a bulk vertex, joined to its triple by edges whose weight is the largest entropy of J_1, J_2, J_3"""
    n = sum(map(len, places))
    weight = max(G.entropy(X) for X in J)
    new = {i: p[0] if len(p) == 1 else n + i for i, p in enumerate(places)}
    vertex = lambda v: new.get(v, n + v)
    edges = [(vertex(x), vertex(y), w) for x, y, w in G.edges]
    return Graph(n, edges + [(n + i, e, weight) for i, p in enumerate(places) if len(p) == 3 for e in p])


def machine_with_triples(M, corners):
    """the inequality of a machine with triples, its sets J_r, and a graph model on which it fails"""
    demands = M.demands()
    J = rhs_sets(demands)
    Q, new_J, places = with_triples(len(demands), lhs_terms(demands, M.K, M.m), J, M.m, corners)
    return Q, new_J, attach_triples(M.violating_graph(), places, J)


def origin_of_the_example():
    """S(i) >= 3 S(i) for the elements i at 011 and i' at 100, which all three RHS terms separate"""
    J = [0b10, 0b01, 0b01]
    assert [label(J, i) for i in range(2)] == [(0, 1, 1), (1, 0, 0)]
    pair = Graph(2, [(0, 1, 1)])
    false = Inequality(2, [(0b01, 1)] + [(X, -1) for X in J])
    # equal terms are collected: S(i) - 3 S(i) = -2 S(i)
    assert pair.entropy(0b01) == 1 and false.value(pair) == 1 - 3
    Q, new_J, places = with_triples(2, [(0b01, 1)], J, 1, SECOND)
    G = attach_triples(pair, places, J)
    # the two triples are A, B, C and E, D, O
    assert [label(new_J, i) for i in range(6)] == [(1, 1, 1), (0, 0, 1), (0, 1, 0), (0, 0, 0), (1, 1, 0), (1, 0, 1)]
    assert Q.q == parse('A + B + C + D + E + ABCDE + ABC', 'ADE + ACD + ABE', 'ABCODE').q
    assert sorted((*sorted(e[:2]), e[2]) for e in G.edges) == sorted(GRAPH.edges) and Q.sides(G) == (7, 9)
    print('S(i) >= 3 S(i) with both elements replaced by triples is Q_5, and the Bell pair, on which it fails by 1 < 3, becomes the graph on which Q_5 fails by 7 < 9')


def check(M, name, parties=None):
    for shape, corners in (('first', FIRST), ('second', SECOND)):
        Q, J, G = machine_with_triples(M, corners)
        assert {label(J, i) for i in range(Q.n)} == LABELS - corners
        assert Q.rhs == {Q.split(X): M.m for X in J} and len(Q.rhs) == 3 and min(Q.bell().values()) >= 0
        assert parties is None or Q.n - 1 == parties[shape]
        assert Q.value(G) == -1
        print(f'{name}, {shape} shape: {Q.n - 1} parties at {8 - len(corners)} corners, three RHS terms with the coefficient {M.m}, no negative Bell value, the value -1 on a graph')


if __name__ == '__main__':
    origin_of_the_example()
    for n in (1, 2, 3):
        check(gray_code_machine(n), f'Gray-code machine with n = {n}', {'first': 8 * n + 9, 'second': 4 * n + 7})
    check(rule_machine([2, 2], RULES, (1, 0)), 'rules on two cells')
    print('PASS: triples for both shapes')
