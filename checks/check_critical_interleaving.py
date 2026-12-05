"""Exact finite comparisons for tagged identification and the fair Boolean multiplexer."""
from functools import lru_cache
from math import atan, comb, pi, sqrt


WEIGHTS = (5, 2, 1, 1, 1)


@lru_cache(None)
def profiles(mask):
    """Weighted first and second depths of all pruned exact local trees."""
    if mask.bit_count() <= 1:
        return {(0, 0)}
    mass = sum(w for i, w in enumerate(WEIGHTS) if mask & (1 << i))
    values = set()
    for left in range(1, mask):
        right = left ^ mask
        if left & mask != left or left >= right:
            continue
        for mean_l, square_l in profiles(left):
            for mean_r, square_r in profiles(right):
                mean = mean_l + mean_r
                values.add((mean + mass, square_l + square_r + 2 * mean + mass))
    return values


def serial(n, limit, denominator, arms):
    """Best completion CDF over predictable mean-optimal whole-row trees."""
    last = [1]
    scale = 1
    max_cost = max(cost for arm in arms for cost, weight in arm)
    for rows in range(1, n + 1):
        def previous(b):
            if b < 0:
                return 0
            return last[b] if b < len(last) else scale

        current = []
        for b in range(max_cost * rows + 1):
            values = [sum(w * previous(b - cost) for cost, w in arm) for arm in arms]
            current.append(max(values))
        last = current
        scale *= denominator
    return last[limit], scale


def tag_first(n, limit, extra, moving, holding, width):
    """Hold up to width−1 active tags, keeping one slot for the next physical read."""
    local_scale = 2 * moving + holding
    scale = (2 * local_scale) ** n
    walk = [1]
    favorable = 0
    for rare in range(n + 1):
        kept = min(rare, width - 1)
        deficit = n + extra * rare - limit
        if deficit <= 0:
            hits = local_scale ** kept
        elif deficit > kept:
            hits = 0
        else:
            top = kept - deficit
            # Reflection at the first downcrossing for a symmetric lazy unit walk.
            hits = sum(walk[:top + 1]) + sum(walk[:top])
        favorable += comb(n, rare) * local_scale ** (n - kept) * hits
        if rare != n and rare < width - 1:
            nxt = [0] * (len(walk) + 2)
            for i, amount in enumerate(walk):
                nxt[i] += moving * amount
                nxt[i + 1] += holding * amount
                nxt[i + 2] += moving * amount
            walk = nxt
    return favorable, scale


@lru_cache(None)
def boolean_profiles(bits, values):
    """Min first and attainable min/max second moments, in integer mass units."""
    if len(set(values)) == 1:
        return (0, 0, 0)
    outcomes = boolean_roots(bits, values)
    best = min(record[0] for record in outcomes)
    return (best, min(lo for mean, lo, hi in outcomes if mean == best),
            max(hi for mean, lo, hi in outcomes if mean == best))


def boolean_roots(bits, values):
    rows = []
    for bit in range(bits):
        children = [boolean_profiles(bits - 1, tuple(v for i, v in enumerate(values)
                                                     if (i >> bit) & 1 == y)) for y in (0, 1)]
        m, lo, hi = (sum(x[j] for x in children) for j in range(3))
        rows.append((len(values) + m, len(values) + 2 * m + lo, len(values) + 2 * m + hi))
    return rows


def main():
    root = profiles(31)
    child = profiles(30)
    assert min(a for a, _ in root) == 20
    assert {v for a, v in root if a == 20} == {50, 54}
    assert min(a for a, _ in child) == 10
    assert {v for a, v in child if a == 10} == {20, 24}
    five_arms = (((1, 5), (3, 5)), ((1, 5), (2, 2), (3, 1), (4, 2)))
    fair_arms = (((1, 2), (4, 2)), ((1, 2), (3, 1), (5, 1)))
    mux = tuple(bool(x & 16) and bool(x & (1 << (3 if (x ^ (x >> 1)) & 1 else 2)))
                for x in range(32))
    assert boolean_profiles(5, mux) == (80, 272, 288)
    assert [r[0] for r in boolean_roots(5, mux)] == [96, 96, 96, 96, 80]
    for label, budget, denominator, arms, extra, moving, holding in (
            ("identification", lambda n: 2 * n, 10, five_arms, 2, 2, 1),
            ("fair multiplexer", lambda n: 5 * n // 2, 4, fair_arms, 3, 1, 0)):
        for n in (16, 64, 256):
            s, unit = serial(n, budget(n), denominator, arms)
            t, scale = tag_first(n, budget(n), extra, moving, holding, n + 1)
            half, half_scale = tag_first(n, budget(n), extra, moving, holding, n // 2)
            assert scale == half_scale and t >= half and half * unit > s * scale
            print(f"{label}, n={n}: mean-optimal serial completion {s/unit:.8f}, "
                  f"half-width completion {half/scale:.8f}, tag-first completion {t/scale:.8f}")
    print("identification limits", sqrt(7 / 5) / (1 + sqrt(7 / 5)), 0.5 + atan(sqrt(2 / 5)) / pi)
    print("fair multiplexer limits", sqrt(11) / (3 + sqrt(11)), 0.5 + atan(sqrt(2) / 3) / pi)


if __name__ == "__main__":
    main()
