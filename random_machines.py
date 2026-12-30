# Paper: Theorems 3.9 and 4.4, Lemmas 3.13 and 3.15, Proposition 2.18, (B.6), (C.1)
"""Random machines with and without gates. If the end word is not reached, the functions h, k_1, k_2 are admissible on all core words and meet all demands. If it is reached, there is a graph model on which the inequality fails. For machines without gates the critical configurations are checked as well."""
import random
from collections import Counter
from itertools import combinations

from inequalities import bits, corner, lhs_terms
from machines import Machine, State, check_deletions


def random_machine(rng, gates, most_bits):
    """a machine with at most the given number of core bits, one or more start words and an end word"""
    while True:
        alphabets = [rng.choice([2, 2, 3]) for _ in range(rng.choice([0, 1, 1, 2]))]
        reads = lambda: {c: rng.randrange(k) for c, k in enumerate(alphabets) if rng.random() < 0.4}
        states = {i: State(rng.choice([1, 2]) if gates else 1, rng.choice([1, -1]), reads()) for i in range(rng.randint(2, 5))}
        pairs = []
        for i in range(rng.choice([1, 1, 2]) if gates else 0):
            G = State(rng.choice([1, 2]), rng.choice([1, -1]), reads())
            states['G', i], states['P', i] = G, G._replace(type=3 - G.type)
            pairs.append((('G', i), ('P', i)))
        density, names = rng.choice([0.5, 0.7, 0.9]), list(states)
        in_pair = {a for pair in pairs for a in pair}
        links = [(a, b) for i, a in enumerate(names) for b in names[:i]
                 if states[a].type == states[b].type and states[a].sign != states[b].sign and not (a in in_pair and b in in_pair) and rng.random() < density]
        ordinary = [a for a in names if a not in {G for G, _ in pairs}]
        some_tape = lambda a: tuple(states[a].reads.get(c, rng.randrange(k)) for c, k in enumerate(alphabets))
        starts = []
        for a in rng.sample(ordinary, min(len(ordinary), rng.choice([1, 1, 2, 3])) if gates else 1):
            starts.append((a, None if gates and rng.random() < 0.4 else some_tape(a)))
        end = rng.choice(ordinary)
        M = Machine(alphabets, states, links, starts, (end, some_tape(end)), pairs)
        if links and M.K <= most_bits:
            return M


def rhs_lemma_applies(M):
    """the hypotheses of the lemma on the RHS terms: every cell is read by some ordinary state, some ordinary state reads no cell, and both signs occur"""
    ordinary = [s for a, s in M.states.items() if a not in M.gates]
    return {c for s in ordinary for c in s.reads} == set(range(M.nu)) and any(not s.reads for s in ordinary) and {s.sign for s in ordinary} == {1, -1}


def is_real_map(demands, K, m, points):
    """whether the points (2h, 2k_1, 2k_2) at all core words, together with the corners of the elements, are a real map for the inequality of the demands: the contraction condition for all pairs of words, each written out over the terms of the list"""
    terms = lhs_terms(demands, K, m)
    words = list(range(1 << K)) + [sum(1 << l for l, (X, _) in enumerate(terms) if X >> i & 1) for i in range(len(demands))]
    # four times the coordinates of the cube
    images = [(k1 - k2 + 2 * m, k1 + k2 + 2 * m, 2 * h + 2 * m) for h, k1, k2 in points] + [tuple(4 * m * x for x in corner(d.function)) for d in demands]
    if any(not 0 <= x <= 4 * m for p in images for x in p):
        return False
    weight = [c for _, c in terms]
    return all(sum(abs(x - y) for x, y in zip(p, q)) <= 4 * sum(weight[l] for l in bits(u ^ v)) for (u, p), (v, q) in combinations(zip(words, images), 2))


def role_of_the_gates(M):
    """'open' if the end word is reached, but only through an open gate; 'closed' if it is not reached, and a run waits at a gate that never opens; otherwise None"""
    before = M.reached()
    if M.end in before:
        links = [(a, b) for a, b in M.links if a not in M.gates and b not in M.gates]
        walls = Machine(M.alphabets, M.states, links, M.starts, M.end, [(G, M.other[G]) for G in M.gates])
        return None if M.end in walls.reached() else 'open'
    return 'closed' if any(a in M.gates and (M.other[a], y) not in before for a, y in before) else None


def check(M, count):
    M.check_words()
    end_reached = M.end in M.reached()
    Q = M.inequality()
    assert min(Q.bell().values()) >= 0
    if rhs_lemma_applies(M):
        assert list(Q.rhs.values()) == [M.m] * 3
        count['three terms'] += 1
    points = M.functions(M.marks())
    assert M.admissible(points)
    demands = M.demands()
    for d in demands:
        # the demands hold with equality at their own words, and the end demand is missed by one unit if the end word is reached
        assert M.excess(points, d.name) == (-2 if d.name[0] == 'end' and end_reached else 0)
    if end_reached:
        G = M.violating_graph()
        assert Q.value(G) == -1 and all(w == 1 for *_, w in G.edges)
        count['largest graph'] = max(count['largest graph'], G.bulk)
    elif M.K <= 7:
        assert is_real_map(demands, M.K, M.m, points)
        count['real maps'] += 1
    count['reached' if end_reached else 'not reached'] += 1


def machines(rng, gates, number, most_bits):
    """checks random machines; if they have gates, half of them are such that the gates have the one role, and half such that they have the other"""
    count, roles = Counter(), Counter()
    while count['reached'] + count['not reached'] < number:
        M = random_machine(rng, gates, most_bits)
        role = role_of_the_gates(M)
        if not gates or role and roles[role] < number // 2:
            check(M, count)
            roles[role] += 1
    assert min(count['reached'], count['not reached'], count['three terms']) >= number // 4 and count['real maps'] >= 20
    print(f'{number} random machines {"with" if gates else "without"} gates, at most {most_bits} core bits: the functions are admissible on all core words, and all demands other than the end demand are met')
    if gates:
        assert roles['open'] == count['reached'] == number // 2 and roles['closed'] == count['not reached']
        print(f'  in {roles["open"]} the end word is reached, and only through an open gate; in {roles["closed"]} it is not reached, and a run waits at a gate that never opens')
    print(f'  end word not reached in {count["not reached"]}: the end demand is met too, and the inequality is valid; for the {count["real maps"]} of them with at most 7 core bits the contraction condition was also checked on all pairs of words')
    print(f'  end word reached in {count["reached"]}: the end demand is missed by 1, and the inequality has the value -1 on a graph model with unit weights and at most {count["largest graph"]} bulk vertices')
    print(f'  the hypotheses of the lemma on the RHS terms hold in {count["three terms"]}, and there the three RHS terms are distinct and none is on the LHS; all Bell values are nonnegative in all cases')


def deletions(rng, number, most_bits):
    done = total = 0
    while done < number:
        M = random_machine(rng, False, most_bits)
        if M.starts[0] != M.end and M.end in M.reached():
            total += check_deletions(M)
            done += 1
    print(f'{number} random machines without gates whose end word is reached, at most {most_bits} core bits: for each of the {total} critical configurations the functions without it are admissible on all pairs of core words outside its region and meet all demands there, and with the region included they violate a condition')


if __name__ == '__main__':
    rng = random.Random(1)
    machines(rng, False, 500, 13)
    machines(rng, True, 1000, 13)
    deletions(rng, 500, 12)
    print('PASS: validity, violating graphs, RHS terms and critical configurations of random machines')
