"""Finite exact replay for the four-bit AND-of-OR witness."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

def answer(x):
    return int(bool(x & 3) and bool(x & 12))

def scan(x, seed):
    queries = 0
    pair = seed & 1
    for step in (1, 2):
        first = (seed >> step) & 1
        for bit in (first, 1-first):
            queries += 1
            if (x >> (2*pair+bit)) & 1:
                break
        else:
            return queries
        pair = 1-pair
    return queries

def coupling(x):
    cost = [scan(x, r) for r in range(8)]
    raw = [2+((r >> 1)&1)+((r >> 2)&1) for r in range(8)]
    order = [0]*8
    for s, r in zip(sorted(range(8), key=raw.__getitem__),sorted(range(8), key=cost.__getitem__)):
        order[s] = r
    return order

def verify():
    crit = [x for x in range(16) if x&3 in (1,2) and (x>>2)&3 in (1,2)]
    for x in range(16):
        costs = [scan(x, r) for r in coupling(x)]
        template = [2+((r>>1)&1)+((r>>2)&1) for r in range(8)]
        assert all(a<=b for a,b in zip(costs,template))
        assert (costs==template)==(x in crit)
    cases = 0
    for n in (1,2):
        weights = Counter()
        for w in product(crit, repeat=n):
            x = sum(v<<(4*i) for i,v in enumerate(w))
            weights[x] += 1
            for j in range(4*n):
                if x>>j & 1:
                    weights[x^(1<<j)] += 1
        labels = {x:sum(answer((x>>(4*i))&15)<<i for i in range(n)) for x in weights}
        @lru_cache(None)
        def risk(mask, known, cap):
            counts = Counter()
            for x, weight in weights.items():
                if x & mask == known:
                    counts[labels[x]] += weight
            best = sum(counts.values())-max(counts.values(),default=0)
            if cap and best:
                for j in range(4*n):
                    b = 1<<j
                    if not mask & b:
                        best=min(best,risk(mask|b,known,cap-1)+risk(mask|b,known|b,cap-1))
            return best
        for b in range(4*n+1):
            numerator=sum(comb(2*n,k) for k in range(2*n+1) if 2*n+k>b)
            assert numerator<=risk(0,0,b)<=numerator*(1+2*n)
            cases+=1
    print(f"Checked 16 local depth couplings and {cases} exact adaptive one-defect Bayes risks.")

if __name__=="__main__":
    verify()
