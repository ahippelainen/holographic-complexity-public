# Paper: Section 1, the count of six-party inequalities
"""Six of the 1877 known six-party inequalities have no three RHS terms that cross pairwise.

Usage: python crossing_counts.py HEIvectors.txt, with the ancillary file of arXiv:2309.06296 (see README.md)."""
import sys
from itertools import combinations

from example import Q5
from inequalities import Inequality, bits


def cross(X, Y, n):
    """whether each part of the split X meets each part of the split Y"""
    return bool(X & Y and X & ~Y and Y & ~X and ((1 << n) - 1) & ~(X | Y))


def crossing_triple(Q):
    return any(all(cross(X, Y, Q.n) for X, Y in combinations(three, 2)) for three in combinations(Q.rhs, 3))


def text(Q):
    side = lambda terms: ' + '.join(('' if c == 1 else str(c)) + ''.join('ABCDEF'[i] for i in bits(X)) for X, c in terms.items())
    return f'{side(Q.lhs)} >= {side(Q.rhs)}'


def read(path):
    """The rows of the file are the coefficients, LHS minus RHS, of the 63 nonempty sets of parties by size and then alphabetically. The purifier is the element 6."""
    sets = [sum(1 << i for i in c) for k in range(1, 7) for c in combinations(range(6), k)]
    with open(path) as f:
        rows = [[int(x) for x in line.split()] for line in f if line.strip()]
    assert len(rows) == 1877 and all(len(row) == 63 for row in rows)
    return [Inequality(7, zip(sets, row)) for row in rows]


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: python crossing_counts.py HEIvectors.txt')
    inequalities = read(sys.argv[1])
    # subadditivity is the only row with nonzero Bell values, which would fail for a wrong order of the coordinates
    assert [text(Q) for Q in inequalities if any(Q.bell().values())] == ['A + B >= AB']
    assert crossing_triple(Q5)
    without = [text(Q) for Q in inequalities if not crossing_triple(Q)]
    assert len(without) == 6
    print('the inequalities without three pairwise crossing RHS terms:', *without, sep='\n  ')
    print('PASS: 6 of 1877')
