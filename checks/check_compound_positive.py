"""Full-support compound oracle and reflected-walk checks using rational arithmetic."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product


def positive_risks(n, b):
    words = tuple(product(range(3), repeat=n))
    plus = tuple(map(Fraction, ('6/16', '9/16', '1/16')))
    minus = (plus[0], plus[2], plus[1])
    mult = __import__('math').prod
    weights = tuple((mult(plus[v] for v in x),mult(minus[v] for v in x)) for x in words)
    labels = tuple(tuple(bool(v) for v in x) for x in words)
    masks = tuple(sum(1 << i for i,x in enumerate(words) if x[j]==v)
                  for j in range(n) for v in (1,2))
    universe = (1 << len(words))-1
    def solve(law):
        @lru_cache(None)
        def risk(live, cap):
            counts = defaultdict(Fraction)
            for i, label in enumerate(labels):
                if live & (1 << i):
                    counts[label] += law[i]
            best = sum(counts.values())-max(counts.values())
            if cap and best:
                for mask in masks:
                    yes = live & mask
                    no = live ^ yes
                    if yes and no:
                        best=min(best,risk(yes,cap-1)+risk(no,cap-1))
            return best
        return risk(universe,b)
    oracle = solve(tuple(a for a,_ in weights))
    common = solve(tuple((a+b)/2 for a,b in weights))
    return oracle,common


for n in range(1,5):
    oracle, common = positive_risks(n, 2*n-1)
    assert common >= Fraction(9,16)**n/4
    assert oracle <= Fraction(21,40)**n
    assert oracle <= common

c,d,z,l = map(Fraction, ('6/16','3/16','1/16','3'))
g=c+d*z+d
alpha=(c+d*z*l+d/l)/g
boundary=(c+d*(1+z)*l)/g
for n in range(8):
    actual=[Fraction(),Fraction()]
    tilted=Fraction()
    for word in product(range(3),repeat=n):
        counts=[0,0]
        hits=0
        for v in word:
            prediction=1 if counts[0]>=counts[1] else 2
            hits+=prediction==v
            if v: counts[v-1]+=1
            assert abs(counts[0]-counts[1])<=hits+1
        a,b=counts
        geom=c**(n-a-b)*d**(a+b)
        actual[0]+=geom*l**(a-b)*z**hits
        actual[1]+=geom*l**(b-a)*z**hits
        tilted+=geom*z**hits*l**abs(a-b)
    assert max(actual)<=tilted<=g**n*(1+boundary/(1-alpha))
print('Verified four full physical mixture/known pairs and all 3280 reflected walk words through length seven.')
