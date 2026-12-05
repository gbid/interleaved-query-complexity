"""Verify the finite full-simplex witness by rational arithmetic."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from json import loads
from pathlib import Path

PROB = (6919, 1381, 319)
DEN = 10**8
UNIT = 10**10
ZERO = F(0)
ONE = F(1)


def floor_at(x, scale):
    return F((x * scale).__floor__(), scale)


def ceil_at(x, scale):
    return -floor_at(-x, scale)


def log_unit(x):
    """Bounds log(x) for 1 <= x <= 2 by a positive atanh series."""
    assert 1 <= x <= 2
    w = (x - 1) / (x + 1)
    w2 = w * w
    term = w
    low = ZERO
    for j in range(12):
        low += 2 * term / (2 * j + 1)
        term *= w2
    return low, low + 2 * term / (25 * (1 - w2))


@lru_cache(None)
def log_bounds(x):
    assert isinstance(x, F) and x > 0
    m = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**m:
        m -= 1
    lo, hi = log_unit(x / F(2)**m)
    l2, h2 = log_unit(F(2))
    if m < 0:
        l2, h2 = h2, l2
    return floor_at(lo+m*l2, UNIT), ceil_at(hi+m*h2, UNIT)


def mass(st):
    return sum(PROB[sum(bits)] * st[0][bits[0]] * st[1][bits[1]]
               for bits in product(range(2), repeat=2))


def available(st):
    for i, col in enumerate(st):
        if col[1] == 0 or sum(col) <= 1 or i and col == st[i-1]:
            continue
        for bit, count in enumerate(col):
            if count:
                yes = [0, 0]
                yes[bit] = 1
                no = list(col)
                no[bit] -= 1
                def child(s):
                    return tuple(sorted(st[:i] + (tuple(s),) + st[i+1:]))
                yield i, bit, child(yes), child(no)


def certify():
    nodes = loads(Path(__file__).with_name('full_simplex_tilt.json').read_text())
    rows, work, ent = [], [], []
    total = 0
    for state, actions in nodes:
        st = tuple(map(tuple, state))
        assert tuple(sorted(st)) == st and len(st) == 2
        feasible = list(available(st))
        assert [(a[0], a[1]) for a in feasible] == [(a[0], a[1]) for a in actions]
        lowers, uppers = [], []
        for (_, _, yes, no), (_, _, weight, ly, ln) in zip(feasible, actions):
            assert rows[ly] == yes and rows[ln] == no
            assert 0 < weight < DEN and mass(yes) + mass(no) == mass(st)
            q, nominal = F(weight, DEN), F(mass(yes), mass(st))
            kl = (q * log_bounds(q / nominal)[1]
                  + (1-q) * log_bounds((1-q)/(1-nominal))[1])
            lowers.append(1 + q*work[ly] + (1-q)*work[ln])
            uppers.append(kl + q*ent[ly] + (1-q)*ent[ln])
            total += 1
        rows.append(st)
        work.append(floor_at(min(lowers, default=ZERO), UNIT))
        ent.append(ceil_at(max(uppers, default=ZERO), UNIT))
    assert rows[-1] == ((2, 2), (2, 2))
    assert work[-1] > F(397244, 100000)
    assert ent[-1] < F(9761, 100000)
    return len(nodes), total, work[-1], ent[-1]


def known():
    t = F(9931, 5000)
    z, r, w = F(150536, 100000), F(593348, 100000), F(386862, 1000000)
    a = (z+z*z)/2
    b = z**3-a
    c = r*r
    d = (r-r*r)/2
    p = -(w*b*c+(1-w)*d*a)/(b*d)
    assert b > 0 > d and 0 < p < 1
    assert w*b/(a+b*p)+(1-w)*d/(c+d*p) == 0
    price = w*log_bounds(z)[0]+(1-w)*log_bounds(r)[0]
    value = w*log_bounds(a+b*p)[1]+(1-w)*log_bounds(c+d*p)[1]
    assert t*price-value > F(489,10000)
    return floor_at(t*price-value, UNIT)


if __name__ == '__main__':
    n, m, W, K = certify()
    print(f'{n} nodes, {m} controls; work >= {W}, entropy <= {K}.')
    print(f'Known-iid exponent >= {known()}; positive rational bounds for every logarithm.')
