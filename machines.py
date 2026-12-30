# Paper: Sections 3.2 and 4.1; Table 2, Definition 4.3, (3.3), (B.4), (B.6), (C.1), Lemma 3.15
"""Machines with and without gates: core words, moves, reached configurations, demands, a violating graph, and the functions h, k_1, k_2 of the proofs.

A state has a type (1 or 2), a sign (1 or -1) and the symbols it reads, {cell: symbol}. A configuration is a pair (state, tape), and a tape is a tuple with one symbol for each cell. A start (a, None) stands for the word of the state a in which every cell that a does not read shows all its symbols. The values of the functions are multiplied by 2, so that they are integers."""
from collections import deque, namedtuple
from itertools import product

from inequalities import Demand, Graph, distance, inequality_of, value

State = namedtuple('State', 'type sign reads')


class Machine:
    def __init__(self, alphabets, states, links, starts, end, pairs=()):
        """alphabets: the number of symbols of each cell; pairs: (gate, partner)"""
        self.alphabets, self.states, self.links, self.starts, self.end = alphabets, states, links, starts, end
        self.nu = len(alphabets)
        self.gates = {G for G, _ in pairs}
        self.other = {a: b for G, P in pairs for a, b in ((G, P), (P, G))}
        self.linked = {a: [] for a in states}
        for a, b in links:
            assert states[a].type == states[b].type and states[a].sign == -states[b].sign and not (a in self.other and b in self.other)
            self.linked[a].append(b)
            self.linked[b].append(a)
        for G, P in pairs:
            assert states[G].type == 3 - states[P].type and (states[G].sign, states[G].reads) == (states[P].sign, states[P].reads)
        assert all(a not in self.gates for a, _ in [*starts, end])
        self.place_bits()

    def rewritten(self, a, b):
        """rho_ab: the number of cells that both states read with different symbols"""
        A, B = self.states[a].reads, self.states[b].reads
        return sum(1 for c in A if c in B and A[c] != B[c])

    def place_bits(self):
        """tape bits, control bits and type bit, in this order, with the least possible g >= 1"""
        first = [sum(self.alphabets[:c]) for c in range(self.nu + 1)]
        self.tape_bit = lambda c, x: 1 << first[c] + x
        self.cell = [sum(self.tape_bit(c, x) for x in range(self.alphabets[c])) for c in range(self.nu)]
        K = first[-1]
        self.tape_bits = (1 << K) - 1
        owner = {a: self.other[a] if a in self.gates else a for a in self.states}
        control = {a: set() for a in owner.values()}
        for a, b in self.links:
            for _ in range(1 + self.rewritten(a, b)):
                control[owner[a]].add(K)
                control[owner[b]].add(K)
                K += 1
        self.g = max(1, max(map(len, control.values())) - 1)
        for own in control.values():
            while len(own) < self.g + 1:
                own.add(K)
                K += 1
        self.control = {a: control[owner[a]] for a in self.states}
        types = {s.type for s in self.states.values()}
        self.type_bit = 1 << K if types == {1, 2} else 0
        self.K = K + (types == {1, 2})
        self.m = 2 * self.K
        # for each state the bits of its window, and the word with the control bits and the symbols of the state and no other tape bit
        self.window, self.lower = {}, {}
        for a, s in self.states.items():
            self.window[a] = (1 << self.K) - 1 & ~self.tape_bits | sum(self.cell[c] for c in s.reads)
            self.lower[a] = sum(1 << b for b in self.control[a]) | sum(self.tape_bit(c, x) for c, x in s.reads.items()) | (self.type_bit if s.type == 2 else 0)
        self.upper = {a: self.lower[a] | self.tape_bits & ~self.window[a] for a in self.states}

    def check_words(self):
        """the sizes of the sets of control bits and of their intersections, the length 2g of every move, and the greater distance of all other configurations of different states that are no gate and partner"""
        partners = lambda a: {a, self.other.get(a, a)}
        for a in self.states:
            assert len(self.control[a]) == self.g + 1
            for b in self.states:
                if b not in partners(a):
                    between = [1 + self.rewritten(x, y) for x in partners(a) for y in partners(b) if y in self.linked[x]]
                    assert len(self.control[a] & self.control[b]) == sum(between) and len(between) <= 1
        words = {z: self.word(z) for z in self.configurations()}
        for z in words:
            after = set(self.moves(z))
            assert all(distance(words[z], words[v]) == 2 * self.g for v in after)
            assert all(distance(words[z], words[v]) > 2 * self.g for v in words if v not in after and v[0] not in partners(z[0]))

    # configurations

    def tapes(self, a=None):
        """all tapes, or those that fit to the state a"""
        reads = self.states[a].reads if a is not None else {}
        return product(*[[reads[c]] if c in reads else range(k) for c, k in enumerate(self.alphabets)])

    def configurations(self):
        return [(a, y) for a in self.states for y in self.tapes(a)]

    def ones(self, z):
        return (z & self.tape_bits).bit_count()

    def word(self, z):
        """the core word of a configuration, or of a start (a, None)"""
        a, y = z
        return self.upper[a] if y is None else self.lower[a] | sum(self.tape_bit(c, x) for c, x in enumerate(y))

    def moves(self, z):
        a, y = z
        old = self.states[a].reads
        for b in self.linked[a]:
            new = self.states[b].reads
            if all(y[c] == x for c, x in new.items() if c not in old):
                yield b, tuple(new.get(c, x) if c in old else x for c, x in enumerate(y))

    def reached(self, avoid=None):
        """the reached configurations, in an order in which they are obtained, each with the configuration before it, which is None for a start; the configuration avoid is left out"""
        before = {(a, y): None for a, tape in self.starts for y in (self.tapes(a) if tape is None else [tape]) if (a, y) != avoid}
        queue = deque(before)
        while queue:
            a, y = z = queue.popleft()
            if a not in self.gates or (self.other[a], y) in before:
                for v in self.moves(z):
                    if v != avoid and v not in before:
                        before[v] = z
                        queue.append(v)
            if a in self.other and a not in self.gates and (self.other[a], y) in before:
                queue.append((self.other[a], y))
        return before

    def critical(self):
        """the configurations that every run from the start to the end passes through, for a machine without gates"""
        assert not self.gates and len(self.starts) == 1 and self.starts[0] != self.end
        before = self.reached()
        assert self.end in before
        return [u for u in before if self.end not in self.reached(avoid=u)]

    # the inequality

    def demands(self):
        """the upper and lower demands of the states, then the start and end demands; the type of a state selects the counter, and a gate has no upper demand"""
        found = []
        for a, s in self.states.items():
            if a not in self.gates:
                found.append(Demand(('upper', a), self.upper[a], (s.type, 1, s.sign), self.g + self.ones(self.upper[a])))
            found.append(Demand(('lower', a), self.lower[a], (s.type, -1, s.sign), self.g - self.ones(self.lower[a])))
        for z in self.starts:
            s, word = self.states[z[0]], self.word(z)
            found.append(Demand(('start', z), word, (3 - s.type, 1, -s.sign), self.ones(word) + 1 - self.g))
        s, word = self.states[self.end[0]], self.word(self.end)
        found.append(Demand(('end', self.end), word, (3 - s.type, -1, -s.sign), -self.ones(word) - self.g))
        return found

    def inequality(self):
        return inequality_of(self.demands(), self.K, self.m)

    def violating_graph(self):
        """a graph model for a machine whose end word is reached, with unit weights. Without gates it is the graph of a run. With gates it is a tree: the bulk vertex of a gate, which has no upper demand, is joined to the end of a run of its own that leads to its partner. The paper proves that the inequality fails on the graph of a run; for the trees the scripts compute the value in each case"""
        before = self.reached()
        demands = self.demands()
        number = {d.name: i for i, d in enumerate(demands)}
        edges, last = [], len(demands) - 1

        def run_to(z):
            """adds a run to z and returns its last bulk vertex"""
            nonlocal last
            run = [z]
            while before[run[-1]] is not None:
                run.append(before[run[-1]])
            a, y = run[-1]
            joined = number['start', (a, y) if (a, y) in self.starts else (a, None)]
            for a, y in reversed(run):
                last += 1
                x = last
                edges.extend([(joined, x, 1), (x, number['lower', a], 1)])
                edges.append((x, run_to((self.other[a], y)) if a in self.gates else number['upper', a], 1))
                joined = x
            return joined

        edges.append((run_to(self.end), number['end', self.end], 1))
        return Graph(len(demands), edges)

    # the functions

    def shown(self, v):
        """the symbols that a word shows in each cell"""
        return [[x for x in range(k) if v & self.tape_bit(c, x)] for c, k in enumerate(self.alphabets)]

    def marks(self):
        """the function w of a state and a word of this state: 1 if all configurations of the state with symbols that the word shows are reached"""
        reached = self.reached()
        return lambda a, v: int(all((a, y) in reached for y in product(*self.shown(v))))

    def marks_avoiding(self, u):
        """the function w' that takes the place of w when the critical configuration u is left out"""
        reached = self.reached(avoid=u)

        def mark(a, v):
            shown = self.shown(v)
            if any(not symbols for symbols in shown):
                return 1
            return int(all(len(symbols) == 1 for symbols in shown) and (a, tuple(symbols[0] for symbols in shown)) in reached)
        return mark

    def functions(self, mark, words=None):
        """the points (2h, 2k_1, 2k_2) at the given core words, by default at all of them in their order"""
        table = {}
        for a in self.states:
            free = self.tape_bits & ~self.window[a]
            part = free
            while True:
                v = self.lower[a] | part
                closed = a in self.gates and not mark(self.other[a], v ^ self.type_bit)
                table[a, part] = 2 * self.ones(v), int(closed), 2 * mark(a, v)
                if not part:
                    break
                part = part - 1 & free
        states = [(a, s.type, s.sign, self.window[a], self.lower[a], self.tape_bits & ~self.window[a], self.type_bit if a in self.other else 0) for a, s in self.states.items()]
        g, points = self.g, []
        for z in range(1 << self.K) if words is None else words:
            h, k = 0, [None, [], []]
            for a, t, sign, window, lower, free, type_bit in states:
                wrong = (z ^ lower) & window
                if wrong & type_bit:
                    continue
                wrong = wrong.bit_count()
                ones, closed, w = table[a, z & free]
                if wrong < g:
                    h += sign * (2 * (g - wrong) - closed)
                f = ones - max(closed, 2 * (wrong - g + closed))
                k[t].append(f)
                k[3 - t].append(f + w)
            points.append((h, max(k[1]), max(k[2])))
        return points

    def in_cube(self, points):
        return all(abs(h) <= self.m and abs(k1) + abs(k2) <= 2 * self.m for h, k1, k2 in points)

    def admissible(self, points):
        """whether functions on all core words are admissible; by the triangle inequality along a shortest path the condition is enough for words that differ in one bit"""
        assert len(points) == 1 << self.K
        for b in range(self.K):
            for z, (h, k1, k2) in enumerate(points):
                if not z >> b & 1:
                    h_, k1_, k2_ = points[z | 1 << b]
                    if abs(h - h_) + max(abs(k1 - k1_), abs(k2 - k2_)) > 2:
                        return False
        return self.in_cube(points)

    def region(self, u):
        """the region of a critical configuration: the words that differ from it in fewer than g bits, all of them in the window of its state"""
        a, word = u[0], self.word(u)
        return {word ^ x for x in submasks(self.window[a]) if x.bit_count() < self.g}

    def admissible_outside(self, points, region):
        """whether the functions are admissible on the core words outside the region. For all pairs of words this says that each of the four functions F = h +- k_c satisfies F(z) <= F(y) + d(z, y) for all z and y. The least value of the right side over all y outside the region is computed one bit at a time"""
        infinite = 10 ** 9
        for c, eps in ((1, 1), (1, -1), (2, 1), (2, -1)):
            F = [infinite if z in region else value((c, eps, 1), p) for z, p in enumerate(points)]
            least = F[:]
            for b in range(self.K):
                bit = 1 << b
                for z in range(len(least)):
                    if not z & bit:
                        x, y = least[z], least[z | bit]
                        if x > y + 2:
                            least[z] = y + 2
                        elif y > x + 2:
                            least[z | bit] = x + 2
            if any(x < F[z] for z, x in enumerate(least) if z not in region):
                return False
        return self.in_cube(p for z, p in enumerate(points) if z not in region)

    def unmet(self, points, region=()):
        """the names of the demands that are not met at some core word outside the region"""
        return [d.name for d in self.demands() if any(value(d.function, p) < 2 * (d.level - distance(z, d.word)) for z, p in enumerate(points) if z not in region)]

    def excess(self, points, name):
        """how far the function of a demand exceeds the level at the word of the demand, times 2"""
        d = next(d for d in self.demands() if d.name == name)
        return value(d.function, points[d.word]) - 2 * d.level


def submasks(x):
    part = x
    while True:
        yield part
        if not part:
            return
        part = part - 1 & x


def check_deletions(M):
    """for every critical configuration u: without u the functions are admissible on all pairs of core words outside the region of u and meet all demands there; the regions are disjoint, and with the region included the functions violate a condition. Returns the number of critical configurations"""
    critical = M.critical()
    used = set()
    for u in critical:
        region = M.region(u)
        assert M.word(u) in region and not region & used
        used |= region
        points = M.functions(M.marks_avoiding(u))
        assert M.admissible_outside(points, region) and not M.unmet(points, region)
        assert not M.admissible(points) or M.unmet(points)
    return len(critical)
