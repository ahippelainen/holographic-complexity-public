# Paper: Sections 4.1 and 4.2; Figures 8 and 9, Theorem 4.4, Lemma 4.6
"""Gates and rule systems: the smallest example of a gate, the rule system on two cells that accepts 10 if it accepts 00 and 11, and random small rule systems.

A rule is a pair (P, further) of a block {cell: symbol} and a list of zero, one or two further blocks on the same cells."""
import random
from itertools import combinations, pairwise, product

from inequalities import distance
from machines import Machine, State

RULES = [({0: 1, 1: 0}, [{0: 0, 1: 0}, {0: 1, 1: 1}]), ({0: 0, 1: 0}, []), ({0: 1, 1: 1}, [])]


def rule_machine(alphabets, rules, y0):
    """the machine with a hub of each type and, for each rule r and each type t, a state that reads the block or a chain of states with gates"""
    sign = {1: 1, 2: -1}
    states = {('H', t): State(t, sign[t], {}) for t in (1, 2)}
    links, pairs, starts = [], [], []
    for r, (P, further) in enumerate(rules):
        for t in (1, 2):
            E = 'E', r, t
            starts.append((E, None))
            if not further:
                states[E] = State(t, -sign[t], P)
                links.append((E, ('H', t)))
                continue
            states[E] = State(t, sign[t], {})
            chain = [E]
            for i, P_i in enumerate(further, 1):
                G, partner, A, D = ('G', i, r, t), ('G*', i, r, t), ('A', i, r, t), ('D', r, t)
                states[G] = State(t, -sign[t], P)
                states[partner] = State(3 - t, -sign[t], P)
                states[A] = State(3 - t, sign[t], P_i)
                pairs.append((G, partner))
                links += [(partner, A), (A, ('H', 3 - t))]
                chain.append(G)
                if i < len(further):
                    states[D] = State(t, sign[t], {})
                    chain.append(D)
            chain.append(('H', t))
            links += pairwise(chain)
    return Machine(alphabets, states, links, starts, (('H', 1), tuple(y0)), pairs)


def accepted(alphabets, rules):
    """the accepted tapes, the least set that contains a tape if some rule matches it and all tapes that this rule asks for are in the set"""
    found = set()
    while True:
        more = {y for y in product(*map(range, alphabets)) for P, further in rules
                if all(y[c] == x for c, x in P.items()) and all(tuple(P_i.get(c, x) for c, x in enumerate(y)) in found for P_i in further)} - found
        if not more:
            return found
        found |= more


def hubs(M):
    """the tapes with which each of the two hubs is reached"""
    return [{y for a, y in M.reached() if a == ('H', t)} for t in (1, 2)]


def gate_example():
    """a gate G between X and Z, with g = 1, without and with a token at the partner of the gate; expected are the values of (2h, 2k_1, 2k_2)"""
    states = {'X': State(1, 1, {}), 'G': State(1, -1, {}), 'Z': State(1, 1, {}), 'G*': State(2, -1, {})}
    expected = {False: {'X': (2, 0, 2), 'G': (-1, -1, 1), 'Z': (2, 0, 0), 'G*': (-2, 0, 0)},
                True: {'X': (2, 0, 2), 'G': (-2, 0, 2), 'Z': (2, 0, 2), 'G*': (-2, 2, 0)}}
    for token in (False, True):
        M = Machine([], states, [('X', 'G'), ('G', 'Z')], [('X', ()), ('G*', ())][:1 + token], ('Z', ()), [('G', 'G*')])
        M.check_words()
        points = M.functions(M.marks())
        assert M.g == 1 and distance(M.lower['G'], M.lower['G*']) == 1 and M.admissible(points)
        assert {a: points[M.lower[a]] for a in states} == expected[token]
        assert (M.end in M.reached()) == token and M.unmet(points) == ([('end', M.end)] if token else [])
        if token:
            assert M.inequality().value(M.violating_graph()) == -1
    print('one gate: the functions have the values of the figure; without a token at the partner they meet all demands, and with it the inequality has the value -1 on a graph model with unit weights')


def not_reached(M):
    """the functions h, k_1, k_2 on the set of all configurations and all words of demands: they are admissible there and meet every demand"""
    demands = M.demands()
    words = sorted({d.word for d in demands} | {M.word(z) for z in M.configurations()})
    points = M.functions(M.marks(), words)
    assert all(abs(p[0] - q[0]) + max(abs(p[1] - q[1]), abs(p[2] - q[2])) <= 2 * distance(z, y) for (z, p), (y, q) in combinations(zip(words, points), 2))
    at = dict(zip(words, points))
    assert M.in_cube(points) and all(M.excess(at, d.name) == 0 for d in demands)


def two_cells():
    M = rule_machine([2, 2], RULES, (1, 0))
    M.check_words()
    assert accepted([2, 2], RULES) == {(0, 0), (1, 1), (1, 0)} and hubs(M) == [accepted([2, 2], RULES)] * 2
    Q, G = M.inequality(), M.violating_graph()
    assert list(Q.rhs.values()) == [M.m] * 3 and min(Q.bell().values()) >= 0
    lhs, rhs = Q.sides(G)
    assert lhs - rhs == -1 and G.bulk == 13
    print(f'rules on two cells: both hubs are reached exactly with the accepted tapes 00, 11 and 10; {len(M.states)} states, {Q.n - 1} parties, and the sides are {lhs} < {rhs} on a tree with {G.bulk} bulk vertices and unit weights')
    for left_out, name in ((1, '00'), (2, '11')):
        rules = [rule for i, rule in enumerate(RULES) if i != left_out]
        M = rule_machine([2, 2], rules, (1, 0))
        assert hubs(M) == [accepted([2, 2], rules)] * 2 and M.end not in M.reached()
        not_reached(M)
        print(f'  without the rule that accepts {name} the end word 10 is not reached; the functions are admissible on the configurations and the words of the demands, and meet all demands')


def random_systems(rng, number):
    count = {True: 0, False: 0}
    largest = 0
    while sum(count.values()) < number:
        alphabets = [rng.choice([2, 3]) for _ in range(rng.choice([2, 2, 3]))]
        rules = []
        for _ in range(rng.randint(2, 5)):
            cells = rng.sample(range(len(alphabets)), rng.choice([1, 2]))
            block = lambda: {c: rng.randrange(alphabets[c]) for c in cells}
            rules.append((block(), [block() for _ in range(rng.choice([0, 1, 2, 2]))]))
        if {c for P, _ in rules for c in P} != set(range(len(alphabets))):
            continue
        tapes = accepted(alphabets, rules)
        y0 = tuple(rng.randrange(k) for k in alphabets)
        M = rule_machine(alphabets, rules, y0)
        assert len(M.states) <= 2 + 16 * len(rules) and hubs(M) == [tapes] * 2
        Q = M.inequality()
        assert list(Q.rhs.values()) == [M.m] * 3 and min(Q.bell().values()) >= 0
        if y0 in tapes:
            G = M.violating_graph()
            assert Q.value(G) == -1
            largest = max(largest, G.bulk)
        else:
            not_reached(M)
        count[y0 in tapes] += 1
    assert min(count.values()) >= number // 10
    print(f'{number} random rule systems with two or three cells and two to five rules: both hubs are reached exactly with the accepted tapes, and the RHS has three terms that are not on the LHS')
    print(f'  the given tape is accepted in {count[True]}, and the inequality has the value -1 on a graph model with at most {largest} bulk vertices; it is not accepted in {count[False]}, and the functions pass the same checks as above')


if __name__ == '__main__':
    gate_example()
    two_cells()
    random_systems(random.Random(1), 200)
    print('PASS: a gate, the rule system on two cells, and random rule systems')
