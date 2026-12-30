# Paper: Proposition 3.11 for the machines of Section 3.3; Section 1 for n = 10
"""The violation of the inequality Q_n of the Gray-code machine, computed a second time: this file shares no code with the other scripts.

On the graph of the run the two sides of Q_n differ by 1, and the element of the start demand has the entropy 1. So Q_n stays false if the coefficient of this element is raised by less than 1. If it is raised by 1, explicit functions on all core words prove that the inequality is valid."""
from itertools import pairwise

if not __debug__:
    raise SystemExit('run without -O: the checks are assertions')

# (counter, its sign, sign of h) of the function of a demand -> which of J_1, J_2, J_3 contain the element
CORNER = {(1, 1, 1): (1, 1, 1), (1, 1, -1): (1, 1, 0), (1, -1, 1): (0, 0, 1), (1, -1, -1): (0, 0, 0),
          (2, 1, 1): (0, 1, 1), (2, 1, -1): (0, 1, 0), (2, -1, 1): (1, 0, 1), (2, -1, -1): (1, 0, 0)}


class GrayCodeInequality:
    """A state is 'H', "H'", '0j' or '1j' with the cell j = 1..n. The tape bits come first: the bit 2(j - 1) + x is 1 if the cell j shows the symbol x."""

    def __init__(self, n):
        self.n, self.g = n, max(n, 2)
        self.sign, self.reads, links = {'H': 1, "H'": -1}, {'H': {}, "H'": {}}, [('H', "H'", 1)]
        for j in range(1, n + 1):
            condition = {i: int(i == j - 1) for i in range(1, j)}
            zero, one = f'0{j}', f'1{j}'
            self.sign |= {zero: -1, one: 1}
            self.reads |= {zero: condition | {j: 0}, one: condition | {j: 1}}
            links += [('H', zero, 1), (zero, one, 2), (one, "H'", 1)]
        control, K = {a: [] for a in self.sign}, 2 * n
        for a, b, common in links:
            for _ in range(common):
                control[a].append(K)
                control[b].append(K)
                K += 1
        for own in control.values():
            while len(own) < self.g + 1:
                own.append(K)
                K += 1
            assert len(own) == self.g + 1
        self.K, self.m = K, 2 * K
        self.control = {a: sum(1 << b for b in own) for a, own in control.items()}
        self.linked = {a: [y if x == a else x for x, y, _ in links if a in (x, y)] for a in self.sign}

    def word(self, a, shown):
        """the word of the state a that shows shown[j - 1], a set of symbols, in each cell j that a does not read"""
        symbols = [{self.reads[a][j]} if j in self.reads[a] else shown[j - 1] for j in range(1, self.n + 1)]
        return self.control[a] | sum(1 << 2 * c + x for c, cell in enumerate(symbols) for x in cell)

    def run(self):
        """the shortest run from the start to the end, by a search in breadth"""
        start, end = ("H'", (0,) * self.n), ("H'", (0,) * (self.n - 1) + (1,))
        before, layer = {start: None}, [start]
        while end not in before:
            following = []
            for a, y in layer:
                for b in self.linked[a]:
                    A, B = self.reads[a], self.reads[b]
                    z = b, tuple(B[j] if j in A and j in B else y[j - 1] for j in range(1, self.n + 1))
                    if all(z[1][j - 1] == x for j, x in B.items()) and z not in before:
                        before[z] = a, y
                        following.append(z)
            layer = following
        run = [end]
        while before[run[-1]]:
            run.append(before[run[-1]])
        return run[::-1]

    def demands(self, extra=0):
        """name -> word, function, level; raising the coefficient 3m/2 - level of the start element by extra lowers its level by extra"""
        found, tape = {}, (1 << 2 * self.n) - 1
        for a, sign in self.sign.items():
            upper, lower = self.word(a, [{0, 1}] * self.n), self.word(a, [set()] * self.n)
            found['upper', a] = upper, (1, 1, sign), self.g + (upper & tape).bit_count()
            found['lower', a] = lower, (1, -1, sign), self.g - (lower & tape).bit_count()
        zero = [{0}] * self.n
        found['start'] = self.word("H'", zero), (2, 1, 1), self.n + 1 - self.g - extra
        found['end'] = self.word("H'", zero[1:] + [{1}]), (2, -1, 1), -self.n - self.g
        return found

    def sides(self, entropy):
        """LHS and RHS for the entropies of sets of demands, the coefficient of S(start), and S(start)"""
        demands = self.demands()
        core = [{i for i, (word, _, _) in demands.items() if word >> b & 1} for b in range(self.K)]
        J = [{i for i, (_, function, _) in demands.items() if CORNER[function][r]} for r in range(3)]
        coefficient = {i: 3 * self.K - level for i, (_, _, level) in demands.items()}
        single = {i: entropy({i}) for i in demands}
        lhs = sum(map(entropy, core)) + sum(coefficient[i] * single[i] for i in demands)
        return lhs, self.m * sum(map(entropy, J)), coefficient['start'], single['start']


def leaves(run):
    """the demands to which each bulk vertex of the graph of the run is joined; the bulk vertices form a path, and all weights are 1"""
    found = [[('upper', a), ('lower', a)] for a, _ in run]
    found[0].append('start')
    found[-1].append('end')
    return found


def entropy_along_the_path(run):
    joined = leaves(run)

    def entropy(X):
        # the least weight of a cut of the path up to the present vertex, with this vertex outside and inside
        outside = inside = 0
        for own in joined:
            members = sum(i in X for i in own)
            outside, inside = min(outside, inside + 1) + members, min(inside, outside + 1) + len(own) - members
        return min(outside, inside)
    return entropy


def entropy_from_all_cuts(run):
    q, attached = len(run), {}
    for j, own in enumerate(leaves(run)):
        for i in own:
            attached[i] = attached.get(i, 0) | 1 << j
    path = [((s ^ s >> 1) & (1 << q - 1) - 1).bit_count() for s in range(1 << q)]

    def entropy(X):
        inside = [bulk for i, bulk in attached.items() if i in X]
        outside = [bulk for i, bulk in attached.items() if i not in X]
        return min(w + sum((bulk & ~s).bit_count() for bulk in inside) + sum((bulk & s).bit_count() for bulk in outside) for s, w in enumerate(path))
    return entropy


def two_sides(n):
    Q = GrayCodeInequality(n)
    run = Q.run()
    assert len(Q.demands()) == 4 * n + 6 and len(run) == (5 if n == 1 else 7 * 2 ** (n - 1) - 1)
    words = [Q.word(a, [{x} for x in y]) for a, y in run]
    assert all((u ^ v).bit_count() == 2 * Q.g for u, v in pairwise(words))
    lhs, rhs, coefficient, start = result = Q.sides(entropy_along_the_path(run))
    if n <= 2:
        assert Q.sides(entropy_from_all_cuts(run)) == result
    assert lhs == rhs - 1 and start == 1
    print(f'n = {n}: {len(Q.demands()) - 1} parties, {len(run)} bulk vertices, sides {lhs} < {rhs}, S(start) = 1 with the coefficient {coefficient}' + (', the same from a list of all cuts' if n <= 2 else ''))


def functions_without_token(Q):
    """h and k at all core words, for the functions h, k_1 = k, k_2 = k"""
    everything = (1 << Q.K) - 1
    states = []
    for a, sign in Q.sign.items():
        free = sum(3 << 2 * (j - 1) for j in range(1, Q.n + 1) if j not in Q.reads[a])
        states.append((sign, Q.word(a, [set()] * Q.n), everything & ~free, free, len(Q.reads[a])))
    h, k = [], []
    for z in range(1 << Q.K):
        wrong = [((z ^ word) & window).bit_count() for _, word, window, _, _ in states]
        h.append(sum(sign * max(Q.g - w, 0) for w, (sign, *_) in zip(wrong, states)))
        k.append(max((z & free).bit_count() + read - max(w - Q.g, 0) for w, (*_, free, read) in zip(wrong, states)))
    return h, k


def validity(n):
    """the functions are admissible, and they meet all demands exactly if the coefficient of S(start) is raised by 1"""
    Q = GrayCodeInequality(n)
    h, k = functions_without_token(Q)
    assert all(2 * abs(x) <= Q.m and 2 * abs(y) <= Q.m for x, y in zip(h, k))
    # neighbors are enough, by the triangle inequality along a shortest path
    assert all(abs(h[z] - h[z ^ 1 << b]) + abs(k[z] - k[z ^ 1 << b]) <= 1 for z in range(1 << Q.K) for b in range(Q.K))
    unmet = [[i for i, (word, (_, eps, sign), level) in Q.demands(extra).items() if any(eps * k[z] + sign * h[z] < level - (z ^ word).bit_count() for z in range(1 << Q.K))] for extra in (0, 1)]
    assert unmet == [['start'], []]
    print(f'n = {n}: the functions are admissible on all {1 << Q.K} core words; they meet every demand except the start demand, and every demand if the coefficient of S(start) is raised by 1')


if __name__ == '__main__':
    for n in range(1, 11):
        two_sides(n)
    for n in (1, 2):
        validity(n)
    print('PASS: Q_n is false for n = 1 to 10, and valid for n = 1 and 2 with the coefficient of S(start) raised by 1')
