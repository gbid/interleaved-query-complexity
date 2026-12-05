"""Generate and validate the small depth-profile certificate for five fair bits."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import sys


def target(x):
    return bool((x >> 4) and ((987 >> (x & 15)) & 1))


def maximal(rows):
    return tuple(sorted(p for p in set(rows)
                        if not any(p != q and all(a <= b for a, b in zip(p, q)) for q in rows)))


@cache
def profile(state):
    digits = [(state // 3**j) % 3 for j in range(5)]
    words = [x for x in range(32) if all(d == 2 or d == ((x >> j) & 1)
                                         for j, d in enumerate(digits))]
    if len({target(x) for x in words}) == 1:
        return ((len(words),)*6,)
    choices = []
    for j in range(5):
        if digits[j] == 2:
            low = profile(state - 2*3**j)
            high = profile(state - 3**j)
            choices.extend((0,)+tuple(a+b for a, b in zip(l, h))[:5]
                           for l in low for h in high)
    return maximal(choices)


def emit():
    table = []
    for state in range(243):
        ps = profile(state)
        assert 1 <= len(ps) <= 2
        codes = [sum(a*64**k for k, a in enumerate(p)) for p in ps]
        table.append(f"({codes[0]},{codes[-1]})")
    lines = [','.join(table[i:i+4]) for i in range(0, len(table), 4)]
    file = Path(__file__).resolve().parents[1] / 'proofs' / 'QueryFairTable.lean'
    file.write_text('import QueryBooleanSeparation\nnamespace QueryDiscount.Fair\n'
                    'def data : Array (ℕ×ℕ) := #[\n' + ',\n'.join(lines)
                    + ']\nend QueryDiscount.Fair\n')


assert profile(242) == ((0,16,16,16,32,32),(0,16,16,24,28,32))
assert 215**9 < 3**26 * 9**9
for counts, atoms in (([1,29],[16,16]),([3,7,7,13],[16,8,4,4])):
    prod = F(1)
    for k, a in zip(counts, atoms):
        prod *= F(32*k,30*a)**k
    assert prod < F(100,57)**30
print('Verified all 243 partial-cube profiles, both row tilts and the joint interleaving bound.')
if '--emit' in sys.argv:
    emit()
