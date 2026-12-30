# Paper: Section 3.3; the words of the run in Section 3.2, Lemmas 3.13, 3.15 and 3.16, Theorem 3.17, (3.10)
"""The Gray-code machine with n cells: the words of its run for n = 1, its inequality, the graph of its run and its critical configurations for n = 1 to 4, and the functions that belong to each critical configuration for n = 1 and 2."""
from machines import Machine, State, check_deletions


def gray_code_machine(n):
    """Cells and symbols are numbered from 0, so the state ('0', j) belongs to the cell j + 1."""
    states = {'H': State(1, 1, {}), "H'": State(1, -1, {})}
    links = [("H'", 'H')]
    for j in range(n):
        condition = {i: int(i == j - 1) for i in range(j)}
        states['0', j] = State(1, -1, {**condition, j: 0})
        states['1', j] = State(1, 1, {**condition, j: 1})
        links += [('H', ('0', j)), (('0', j), ('1', j)), (('1', j), "H'")]
    zero = (0,) * n
    return Machine([2] * n, states, links, [("H'", zero)], ("H'", zero[1:] + (1,)))


def words_of_the_run():
    """the five words of the run for n = 1, printed as control bits | tape bits; the order of the control bits is free, so the columns are compared as multisets"""
    M = gray_code_machine(1)
    run = {("H'", (0,)): '1000101|10', ('H', (0,)): '1100010|10', (('0', 0), (0,)): '0111000|10', (('1', 0), (1,)): '0011100|01', ("H'", (1,)): '1000101|01'}
    computed = [[M.word(z) >> b & 1 for b in range(M.K)] for z in run]
    printed = [[int(x) for x in row.replace('|', '')] for row in run.values()]
    assert (M.g, M.K) == (2, 9) and sorted(zip(*printed)) == sorted(zip(*computed))
    assert [row[:2] for row in computed] == [row[-2:] for row in printed]
    print('n = 1: the words of the run, control bits | tape bits, are ' + ', '.join(run.values()) + ', with K = 9 and g = 2')


def tapes_form_a_path(n):
    """the changes of single cells arrange all tapes in one path; they are read off from the moves between ('0', j) and ('1', j)"""
    M = gray_code_machine(n)
    changes = {y: [] for y in M.tapes()}
    for z in M.configurations():
        for b, y in M.moves(z):
            if y != z[1]:
                changes[z[1]].append(y)
    tape, last, steps = (0,) * n, None, 0
    while following := [y for y in changes[tape] if y != last]:
        assert len(following) == 1
        tape, last, steps = following[0], tape, steps + 1
    assert steps == 2 ** n - 1 and tape == M.end[1] and sum(map(len, changes.values())) == 2 * steps


def machine_and_run(n):
    M = gray_code_machine(n)
    assert M.g == max(n, 2)
    M.check_words()
    Q, G, q = M.inequality(), M.violating_graph(), 5 if n == 1 else 7 * 2 ** (n - 1) - 1
    assert Q.n - 1 == 4 * n + 5
    # three RHS terms that did not cancel against the LHS
    assert list(Q.rhs.values()) == [M.m] * 3 and min(Q.bell().values()) >= 0
    # the configurations and moves form a tree
    configurations = M.configurations()
    assert sum(1 for z in configurations for _ in M.moves(z)) == 2 * (len(configurations) - 1) and len(M.reached()) == len(configurations)
    assert G.bulk == q and all(w == 1 for *_, w in G.edges)
    assert len(M.critical()) == q
    lhs, rhs = Q.sides(G)
    assert rhs == 3 * M.m * (q + 1) and lhs == rhs - 1
    print(f'n = {n}: {Q.n - 1} parties, {len(Q.lhs)} distinct terms on the LHS and {len(Q.rhs)} on the RHS, least Bell value {min(Q.bell().values())}; the graph of the run has {G.bulk} bulk vertices and unit weights, and the sides are {lhs} < {rhs}, value {lhs - rhs}; {len(M.critical())} critical configurations')


if __name__ == '__main__':
    words_of_the_run()
    for n in range(1, 9):
        tapes_form_a_path(n)
    print('n = 1 to 8: the changes of the cells form a path through all 2^n tapes from 0...0 to 0...01')
    for n in range(1, 5):
        machine_and_run(n)
    for n in (1, 2):
        count = check_deletions(gray_code_machine(n))
        print(f'n = {n}: for each of the {count} critical configurations the functions without it are admissible on all pairs of core words outside its region and meet all demands there, and with the region included they violate a condition')
    print('PASS: the Gray-code machine for n = 1 to 4, its critical configurations with their functions for n = 1 and 2')
