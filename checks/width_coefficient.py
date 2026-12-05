"""Certified small-width budget coefficient for rational finite iid query tables.

The full certificate search is a computability algorithm. Fine enclosures for
strict models may need intractably large packet enumerations. Its initial
interval already includes the exact variance test and the single-bank bound.
"""
import argparse
import json
from fractions import Fraction as F
from itertools import count, product
from math import ceil, lcm

from central_packet_game import game_data, lattice_values, limit_enclosure, serial_enclosure
from decide_query_interleaving import decide, sqrt_bounds


def stock_representatives(r, denominator, floor_stock, cap):
    """Cover every coordinate and total-stock comparison against the same lattice."""
    assert floor_stock * denominator == int(floor_stock * denominator)
    assert cap * denominator == int(cap * denominator)
    lo = int(floor_stock * denominator)
    top = int(cap * denominator)
    # A signed coordinate can exceed the width because the others can be negative.
    hi = top - (r - 1) * lo
    for floors in product(range(lo, hi + 1), repeat=r):
        if sum(floors) > top:
            continue
        for fractional in product((False, True), repeat=r):
            m = sum(fractional)
            # Replace positive fractional parts by their mean, then preserve its
            # sum's integer threshold cell (including each equality face).
            for half_sum in (range(1, 2 * m) if m else (0,)):
                if 2 * sum(floors) + half_sum > 2 * top:
                    break
                part = F(half_sum, 2 * m) if m else F(0)
                yield tuple((f + (part if bit else 0)) / denominator
                            for f, bit in zip(map(F, floors), fractional))


def supplied_packet_upper(initial, edges, q, T, K, resolution, unit, margins):
    root = initial.index(1)
    proper = [i for i in range(len(initial)) if i != root]
    C, r = len(edges) + 3, len(initial)
    cap = 1 + F(r * C, K)
    horizon = q * ((T + 1) * K + 4 * r * C) + 2
    denominator = K * lcm(*(x.denominator for edge in edges for x in edge.change))
    upper = [F(0)] * len(margins)
    for z in stock_representatives(len(proper), denominator, -F(C, K), cap):
        start = list(z)
        start.insert(root, F(T))
        values = lattice_values(tuple(start), edges, K, C, horizon, resolution,
                                unit, [x + horizon * unit for x in margins], cap, proper)
        upper = [max(a, b) for a, b in zip(upper, values)]
    return [min(F(1), v + F(horizon, 2 * resolution)) for v in upper]


def tuple_shell(total, length):
    """Positive tuples of a fixed sum, for fair enumeration."""
    if length == 1:
        if total > 0:
            yield (total,)
        return
    for first in range(1, total - length + 2):
        for rest in tuple_shell(total - first, length - 1):
            yield (first, *rest)


def mass_lower(table, data, j, radius, prec):
    width_root = 2 ** j
    width = F(1, width_root**2)
    initial, edges, variance = data
    low, high = variance["root_variance"], variance["root_max_variance"]
    K = prec**8
    q, C, r = len(table["weights"]), len(edges) + 3, len(initial)
    shrink = (variance["kappa"] + r * C + r + 8) / width
    J = (q + 1)**2 * (4 * (shrink + 2) + variance["kappa"] + r * (C + 2) + 2)
    if J * prec**2 >= K or 2 * shrink > K or 2 * variance["terminal_variance"] > K * low:
        return F(0)
    horizon = q * K + len(edges) + 2
    resolution, unit = prec * horizon, F(1, prec * horizon)
    subtotal = F(0)
    for i in range(-radius * prec, radius * prec):
        x, y = F(i, prec), F(i + 1, prec)
        wlo, _ = limit_enclosure(**table, K=K, resolution=resolution, unit=unit,
                                 margin=x, eta=F(1, prec), width=width)
        if wlo == 0:
            continue
        _, fhi = serial_enclosure(low, high, y, prec)
        subtotal += max(F(0), wlo - fhi) / ((high if i < 0 else low) * prec)
    return sqrt_bounds(low * high, prec)[0] * width_root * subtotal


def try_upper(table, data, b, R1, R2, s, prec, current):
    initial, edges, variance = data
    low, high = variance["root_variance"], variance["root_max_variance"]
    q, d, r = len(table["weights"]), len(edges), len(initial)
    C = d + 3
    k = ceil(2 + C + 2 * q**2 * (1 + 3 * r * C) / low)
    a = 1 + ceil(sqrt_bounds(2 * k * high)[1])
    B = current + 2
    Q, L = 2 * k + 4 * (a + 1) + 3, 1 + 1 / low
    M = 1 + ceil(48 * a**4 + 24 * L * (a + B + Q + 2 * k + 1) * max(1, 16 * high)**3)
    bound = b + F(64 * M, 7 * R1**3)
    if (b > B or bound >= current or R2 < R1 or R1 < 12 * (1 + sqrt_bounds(high)[1])
            or s < max(4 * B, 2 * (Q + k), 2) or 32 * M > 15 * s * R1**4):
        return None
    T = s**2
    v = 2 * k + F(4 * (a + 1) * s, R2)
    P = 160 * (d + 1)**5 * (q + 1)**4 * (q * (T + 1 + 4 * r * C) + d + 4)
    K, eta = prec**8, F(1, prec)
    error = F(P, K) / eta**4
    if error >= 1:
        return None
    horizon = q * ((T + 1) * K + 4 * r * C) + 2
    resolution, unit = prec * horizon, F(1, prec * horizon)
    grid = range(-R1 * s * prec, R2 * s * prec)
    margins = [F(i + 1, prec) + 4 * eta for i in grid]
    uppers = supplied_packet_upper(initial, edges, q, T, K, resolution, unit, margins)
    for i, upper in zip(grid, uppers):
        numerator = F(i, prec) + b
        # F(numerator/sqrt(t)) is the two-piece law with variances multiplied by t.
        for time in (T - v - k, T - v + k):
            lower, _ = serial_enclosure(time * low, time * high, numerator, prec)
            if upper + error >= lower:
                return None
    shift_mean = bound - b
    second = b**2 + 2 * b * shift_mean + F(128 * M * s, 3 * R1**2)
    return bound, v, second


def coefficient(table, tolerance, profile=False):
    """Return coefficient bounds or a computable global expansion modulus H."""
    if tolerance <= 0:
        raise ValueError("tolerance must be positive")
    initial_report = decide(**table, width_saving=True)
    if "width_saving_lower" not in initial_report:
        raise ValueError("the coefficient theorem assumes A<D")
    lo, hi = (F(initial_report[key]) for key in ("width_saving_lower", "width_saving_upper"))
    if hi == 0:
        return F(0) if profile else (lo, hi)
    if not profile and hi - lo <= tolerance:
        return lo, hi

    data = game_data(**table)
    variance = data[2]["root_variance"]
    derivative = 1 + 1 / variance
    target = tolerance / derivative if profile else tolerance
    if profile:
        # The modulus needs witnesses for both the compact mass and the
        # finite translated barrier. The zero mass at this compact is valid.
        lo, hi = F(0), hi + 1
    lower_j, lower_radius = 1, 1
    barrier = None
    for stage in count(3):
        for j, radius, prec in tuple_shell(stage, 3):
            lower = mass_lower(table, data, j, radius, prec)
            if lower > lo:
                lo, lower_j, lower_radius = lower, j, radius
        for num, den, R1, R2, s, prec in tuple_shell(stage, 6):
            result = try_upper(table, data, F(num, den), R1, R2, s, prec, hi)
            if result is not None:
                hi, time_shift, second = result
                barrier = (s**2, time_shift, second)
        if hi - lo <= target:
            if not profile:
                return lo, hi
            if barrier:
                T, time_shift, second = barrier
                inverse_beta = 4**lower_j
                kernel = 16 * (1 + 1 / variance + 1 / variance**2)
                lower_error = kernel * (lower_radius**2 + 2 * lower_radius) * inverse_beta
                upper_error = hi * derivative + 2 * (time_shift + derivative * second)
                inverse_cutoff = max(2 * inverse_beta, T + 3, 2 * time_shift + 3)
                return max(inverse_cutoff, max(lower_error, upper_error) + derivative * hi**2)


def self_check():
    reps = set(stock_representatives(2, 1, F(0), F(2)))
    def signature(z):
        def cell(x):
            return (int(x // 1), x.denominator == 1)
        return tuple(cell(x) for x in (*z, sum(z)))
    signatures = {signature(z) for z in reps}
    for x, y in product(range(15), repeat=2):
        if x + y <= 14:
            assert signature((F(x, 7), F(y, 7))) in signatures
    from central_packet_game import Edge
    edges = [Edge((F(-1), F(1)), F(0)), Edge((F(0), F(-1)), F(0))]
    assert lattice_values((F(1), F(1)), edges, 1, 0, 3, 1, F(1), [F(0)], F(1), [1]) == [1]
    upper = supplied_packet_upper((F(1),), [Edge((F(-1),), F(0))], 1, 2, 1, 40,
                                  F(1, 128), [F(-5), F(5)])
    assert upper == [F(21, 80), F(1)]
    signed = {signature(z) for z in stock_representatives(2, 1, F(-1), F(1))}
    for x, y in product(range(-7, 15), repeat=2):
        if x + y <= 7:
            assert signature((F(x, 7), F(y, 7))) in signed
    equal = dict(weights=[1, 1, 1, 1, 2, 4], tests=list(range(64)), outputs=[1 << i for i in range(6)])
    assert coefficient(equal, F(1, 1_000_000)) == (0, 0)
    assert coefficient(equal, F(1, 100), profile=True) == 0
    strict = dict(equal, weights=[1, 1, 1, 1, 2, 5])
    lo, hi = coefficient(strict, F(100))
    assert F(30898, 100000) < lo <= hi < 100
    assert len(list(tuple_shell(7, 3))) == 15
    print("Signed stock cells, equality faces, supplied inventory, initial coefficient certificates and fair enumeration passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=argparse.FileType("r"))
    parser.add_argument("--tolerance", type=F, default=F(1, 10))
    parser.add_argument("--profile-modulus", action="store_true",
                        help="compute H with translation error at most tolerance*sqrt(width)+H*width")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        self_check()
    elif args.table:
        result = coefficient(json.load(args.table), args.tolerance, args.profile_modulus)
        if args.profile_modulus:
            print(json.dumps({"epsilon": str(args.tolerance), "H": str(result)}))
        else:
            lo, hi = result
            print(json.dumps({"lower": str(lo), "upper": str(hi)}))
    else:
        parser.error("provide a JSON table or --self-check")
