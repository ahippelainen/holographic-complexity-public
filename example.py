# Paper: Sections 2 and 3.1; Q_5 is (1.1), Table 1, Figures 1 and 5, the demands (2.16), the row (3.1)
"""The five-party inequality Q_5: its Bell values, the graph on which it fails, why it has no real map, its demands, and why it holds on every graph with a single bulk vertex."""
from itertools import product

from inequalities import Demand, Graph, Inequality, corner, distance, inequality_of, value

ELEMENTS = 'ABCDEO'

# function, corner in units of m; the coordinate r is 1 if an element with this corner belongs to J_r
TABLE = {(1, 1, 1): (1, 1, 1), (1, 1, -1): (1, 1, 0), (1, -1, 1): (0, 0, 1), (1, -1, -1): (0, 0, 0),
         (2, 1, 1): (0, 1, 1), (2, 1, -1): (0, 1, 0), (2, -1, 1): (1, 0, 1), (2, -1, -1): (1, 0, 0)}

# two core bits, m = 2; the bulk vertices z_1 and z_2 have the core words 11 and 00
K, m, z1, z2 = 2, 2, 0b11, 0b00
DEMANDS = [Demand('A', z1, (1, 1, 1), 1), Demand('B', z1, (1, -1, 1), 1), Demand('C', z1, (2, 1, -1), 1),
           Demand('D', z2, (1, 1, -1), 1), Demand('E', z2, (2, -1, 1), 1), Demand('O', z2, (1, -1, -1), 1)]


def parse(lhs, rhs, names=ELEMENTS):
    """the inequality lhs >= rhs, with the elements numbered in the order of the names"""
    terms = lambda side, c: [(sum(1 << names.index(e) for e in term), c) for term in side.split(' + ')]
    return Inequality(len(names), terms(lhs, 1) + terms(rhs, -1))


Q5 = parse('A + B + C + D + E + ABCDE + ABC', 'ADE + ACD + ABE')
# the bulk vertices z_1 and z_2 have the numbers 6 and 7
GRAPH = Graph(6, [(0, 6, 1), (1, 6, 1), (2, 6, 1), (3, 7, 1), (4, 7, 1), (5, 7, 1), (6, 7, 1)])


def violation():
    separated = [ELEMENTS[i] + ELEMENTS[j] for (i, j), b in Q5.bell().items() if b]
    assert separated == ['AD', 'AE', 'BE', 'BO', 'CD', 'CO'] and set(Q5.bell().values()) == {0, 2}
    print(f'Q_5: the Bell values are 2 for the pairs {", ".join(separated)} and 0 for the other nine')
    assert all(GRAPH.entropy(X) == 1 for X in Q5.lhs) and all(GRAPH.entropy(X) == 3 for X in Q5.rhs) and Q5.sides(GRAPH) == (7, 9)
    print('on the graph with two bulk vertices every LHS term has the entropy 1 and every RHS term the entropy 3, and the sides are 7 < 9')


def corners():
    for function, point in TABLE.items():
        assert corner(function) == point
        for M in (2, 4):
            for p in product(range(M + 1), repeat=3):
                # the coordinates h, k_1, k_2, times 2
                h, k1, k2 = 2 * p[2] - M, 2 * (p[0] + p[1] - M), 2 * (p[1] - p[0])
                assert 2 * sum(abs(a - M * b) for a, b in zip(p, point)) == 3 * M - value(function, (h, k1, k2))
    print('the distance to each of the eight corners is 3m/2 minus its function, at all integer points of the cube for m = 2 and 4')


def no_map():
    """The distances of a point to three corners add up to at least 3, if in each coordinate two of them agree and the third differs, and to 3 only at the point with the coordinates of the majority."""
    forced = []
    for elements in ('ABC', 'DEO'):
        columns = list(zip(*[corner(DEMANDS[ELEMENTS.index(e)].function) for e in elements]))
        assert all(sum(column) in (1, 2) for column in columns)
        forced.append(tuple(sum(column) // 2 for column in columns))
    assert forced == [(0, 1, 1), (1, 0, 0)]
    print('a real map has to send z_1 to 011 and z_2 to 100, which are at distance 3, while the words of z_1 and z_2 are at distance 1')


def demands():
    assert inequality_of(DEMANDS, K, m).q == {X: 2 * c for X, c in Q5.q.items()}
    # the sum of the six demands, each taken at its own word: the coefficients of h, k_1, k_2 at z_1 and at z_2
    total = {z1: [0, 0, 0], z2: [0, 0, 0]}
    for d in DEMANDS:
        c, eps, sigma = d.function
        total[d.word][c] += eps
        total[d.word][0] += sigma
    assert total == {z1: [1, 0, 1], z2: [-1, 0, -1]} and sum(d.level for d in DEMANDS) == 6 and distance(z1, z2) == 2
    print('the six demands give twice Q_5; they add up to (h + k_2)(z_1) - (h + k_2)(z_2) >= 6, but the core words of z_1 and z_2 are at distance 2')


def one_bulk_vertex():
    """admissible functions on each single core word that meet all demands there"""
    for z, point in ((z1, (1, 0, 2)), (z2, (-1, 0, -2)), (0b01, (0, 0, 0)), (0b10, (0, 0, 0))):
        h, k1, k2 = point
        assert 2 * abs(h) <= m and abs(k1) + abs(k2) <= m
        assert all(value(d.function, point) >= d.level - distance(z, d.word) for d in DEMANDS)
    print('at each single core word all six demands can be met, so Q_5 holds on every graph with at most one bulk vertex')


def row():
    """the row of q core words without a tape: the word z_j has ones at the bits j and j + 1, and its height has the sign of the entry j of the list signs"""
    for q in range(2, 9):
        words, signs = [0b11 << j for j in range(q)], [1 - 2 * (j % 2) for j in range(q)]
        list_of_demands = [Demand(f'{eps} {j}', words[j], (1, eps, signs[j]), 1) for j in range(q) for eps in (1, -1)]
        list_of_demands += [Demand('first', words[0], (2, 1, -signs[0]), 1), Demand('last', words[-1], (2, -1, -signs[-1]), 1)]
        Q, first = inequality_of(list_of_demands, q + 1, 2), 2 * q + 2
        edges = [(2 * j + e, first + j, 1) for j in range(q) for e in (0, 1)] + [(first + j, first + j + 1, 1) for j in range(q - 1)]
        left, right = Q.sides(Graph(first, edges + [(2 * q, first, 1), (2 * q + 1, first + q - 1, 1)]))
        assert min(Q.bell().values()) >= 0 and left - right == -4
        if q == 2:
            names = 'ABDOCE'
            assert Q.q == {X: 2 * c for X, c in parse('A + B + C + D + E + ABCDE + ABC', 'ADE + ACD + ABE', names).q.items()}
    print('the row of q words is false for q = 2 to 8, with the value -4 on its graph of q bulk vertices, and for q = 2 it is twice Q_5')


if __name__ == '__main__':
    violation()
    corners()
    no_map()
    demands()
    one_bulk_vertex()
    row()
    print('PASS: the example Q_5')
