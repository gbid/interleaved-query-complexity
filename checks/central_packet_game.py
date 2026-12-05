"""Certified rational enclosure of one finite central Gaussian packet game.

Input is the same JSON raw table as decide_query_interleaving.py. The outer
mesh theorem turns these game values, at shifted budgets, into physical-limit
bounds when its explicit model-dependent K conditions hold.
"""
import argparse
import json
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from math import comb, isqrt

from decide_query_interleaving import residual_table


@dataclass(frozen=True)
class Edge:
    change: tuple
    variance: F


def game_data(weights, tests, outputs):
    root, table = residual_table(weights, tests, outputs)
    states, todo = set(), [root]
    while todo:
        state = todo.pop()
        if state in states or not table[state].optimal_children:
            continue
        states.add(state)
        for _, yes, no in table[state].optimal_children:
            todo.extend((yes, no))
    states = sorted(states)
    index = {s: i for i, s in enumerate(states)}
    edges = []
    for state in states:
        for _, yes, no in table[state].optimal_children:
            change = [F(0)] * len(states)
            change[index[state]] -= 1
            a, b = table[yes], table[no]
            p = F(a.mass, table[state].mass)
            if yes in index:
                change[index[yes]] += p
            if no in index:
                change[index[no]] += 1 - p
            delta = F(a.mean_numerator, a.mass) - F(b.mean_numerator, b.mass)
            edges.append(Edge(tuple(change), p * (1 - p) * delta**2))
    initial = tuple(F(s == root) for s in states)
    C, q, d = len(edges) + 3, len(weights), len(edges)
    seed_coefficient = 2 * (C + 3) * sum(F(table[root].mass, table[s].mass) for s in states) + len(states) + 2
    P = 160 * d**5 * (q + d + 2) * (q + 1)**4
    J = (q + 1)**2 * (4 * (seed_coefficient + 1) + seed_coefficient + len(states) * (C + 2) + 2)
    root_min, root_max = table[root].variances()
    serial_at_every_width = all(
        table[s].variances()[1] * root_min <= table[s].variances()[0] * root_max for s in states
    )
    constants = dict(kappa=seed_coefficient, P=P, J=J, root_variance=root_min,
                     root_max_variance=root_max, serial_at_every_width=serial_at_every_width,
                     terminal_variance=C * sum(table[s].variances()[0] for s in states))
    return initial, edges, constants


def lattice_distribution(variance, resolution, unit):
    """Integer lattice increments under a rounded, normalized Rademacher sum."""
    if variance == 0:
        return ((0, F(1)),)
    n = resolution**2
    masses = defaultdict(int)
    for k in range(n + 1):
        gap = 2 * k - n
        square = gap**2 * variance / (n * unit**2)
        magnitude = isqrt(square.numerator // square.denominator)
        masses[-magnitude if gap < 0 else magnitude] += comb(n, k)
    return tuple((j, F(w, 1 << n)) for j, w in sorted(masses.items()))


def lattice_values(initial, edges, K, C, horizon, resolution, unit, margins, open_cap=None, nonroot_indices=None):
    """Finite backward induction with exact inventory and public move count.

    Equal transition/variance columns may be merged inside this evaluation:
    C and the horizon have already been fixed using the complete action list.
    """
    nonroot = ([i for i, mass in enumerate(initial) if mass == 0]
               if nonroot_indices is None else nonroot_indices)
    moves = list(dict.fromkeys(edges))
    zero = (0,) * len(moves)
    inventory = {zero: initial}
    levels = [{(zero, 0)}]
    laws = [lattice_distribution(e.variance / K, resolution, unit) for e in moves]
    floors = [x // unit for x in margins]
    arcs, terminal = {}, {}
    for step in range(horizon + 1):
        next_level = set()
        for counts, cost in levels[-1]:
            if counts not in arcs:
                current = inventory[counts]
                terminal[counts] = all(abs(v) <= F(C, K) for v in current)
                choices = []
                if step != horizon:
                    for i, edge in enumerate(moves):
                        updated = tuple(x + y / K for x, y in zip(current, edge.change))
                        if any(v < -F(C, K) for v in updated):
                            continue
                        if open_cap is not None and sum(updated[j] for j in nonroot) > open_cap:
                            continue
                        child = list(counts)
                        child[i] += 1
                        child = tuple(child)
                        inventory[child] = updated
                        choices.append((i, child))
                arcs[counts] = choices
            for i, child in arcs[counts]:
                next_level.update((child, cost + jump) for jump, _ in laws[i])
        if step != horizon:
            levels.append(next_level)
    future = {}
    for level in reversed(levels):
        here = {}
        for counts, cost in level:
            best = [F(terminal[counts] and cost <= cut) for cut in floors]
            for i, child in arcs[counts]:
                for j in range(len(floors)):
                    candidate = sum(w * future[child, cost + jump][j] for jump, w in laws[i])
                    best[j] = max(best[j], candidate)
            here[counts, cost] = best
        future = here
    return future[zero, 0]


def game_width_cap(width, nstates, C, K):
    if width is None:
        return None
    if not 0 <= width <= 1:
        raise ValueError("width must be a fraction between zero and one")
    return width + F(nstates * C, K)


def enclosure(weights, tests, outputs, K, resolution, unit, margin, width=None):
    if K <= 0 or resolution <= 0 or unit <= 0:
        raise ValueError("K, resolution and lattice unit must be positive")
    initial, edges, _ = game_data(weights, tests, outputs)
    horizon = len(weights) * K + len(edges) + 2
    C = len(edges) + 3
    open_cap = game_width_cap(width, len(initial), C, K)
    if not edges:
        point = int(margin >= 0)
        return F(point), F(point)
    slack = horizon * unit
    low, high = lattice_values(initial, edges, K, C, horizon, resolution, unit,
                               [margin - slack, margin + slack], open_cap)
    error = F(horizon, 2 * resolution)
    return max(0, low - error), min(1, high + error)


def serial_enclosure(min_variance, max_variance, margin, resolution):
    """Enclose the analytic serial CDF, including the canonical step at zero."""
    if max_variance == 0 or (min_variance == 0 and margin >= 0):
        point = F(margin >= 0)
        return point, point
    variance, other = (max_variance, min_variance) if margin <= 0 else (min_variance, max_variance)
    # The weight in the two-piece Gaussian tail is 1/(1+sqrt(other/variance)).
    radicand = resolution**2 * F(other, variance)
    k = isqrt(radicand.numerator // radicand.denominator)
    upper_root = k if k*k == radicand else k+1
    weight_low = F(resolution, resolution+upper_root)
    weight_high = F(resolution, resolution+k)
    if margin == 0:
        return weight_low, weight_high
    # Compare one Rademacher sum with the nonpositive threshold −|margin|/sqrt(variance).
    trials = resolution**2
    tail_count, coefficient = 0, 1
    for successes in range(trials // 2 + 1):
        gap = trials-2*successes
        if gap**2 * variance < margin**2 * trials:
            break
        tail_count += coefficient
        coefficient = coefficient * (trials-successes) // (successes+1)
    mass = F(tail_count, 1 << trials)
    err = F(1, 2 * resolution)
    low = max(0, 2 * weight_low * (mass - err))
    high = min(1, 2 * weight_high * (mass + err))
    return (low, high) if margin < 0 else (1 - high, 1 - low)


def limit_enclosure(weights, tests, outputs, K, resolution, unit, margin, eta, width=None):
    """Enclose the physical limiting CDF using rational outer and inner bounds."""
    if min(K, resolution, unit, eta) <= 0:
        raise ValueError("mesh, resolution, lattice spacing and eta must be positive")
    initial, edges, data = game_data(weights, tests, outputs)
    kappa, P, J = data["kappa"], data["P"], data["J"]
    C, r = len(edges) + 3, len(initial)
    open_cap = game_width_cap(width, r, C, K)
    shrink = kappa
    if width == 0 or data["serial_at_every_width"]:
        return serial_enclosure(data["root_variance"], data["root_max_variance"], margin, resolution)
    if width is not None:
        shrink = (kappa + r * C + r + 8) / width
        J = (len(weights) + 1)**2 * (4 * (shrink + 2) + kappa + r * (C + 2) + 2)
    if 2 * shrink > K or 2 * data["terminal_variance"] > K * data["root_variance"]:
        return F(0), F(1)
    lower_cost = F(J, K) / eta**2
    upper_cost = F(P, K) / eta**4
    if lower_cost >= 1 and upper_cost >= 1:
        return F(0), F(1)
    # The variance scaling lies between 1−shrink/K and 1.
    center = margin - 4 * eta
    conservative = min(center, center / (1 - shrink / K))
    horizon = len(weights) * K + len(edges) + 2
    slack = horizon * unit
    low, high = lattice_values(initial, edges, K, len(edges) + 3, horizon, resolution,
                               unit, [conservative - slack, margin + 4 * eta + slack], open_cap)
    integration = F(horizon, 2 * resolution)
    return max(0, low - integration - lower_cost), min(1, high + integration + upper_cost)


def self_check():
    root = (F(1),)
    edge = Edge((F(-1),), F(1))
    # With one obligatory packet at K=1,C=0,horizon=1 and four Bernoulli
    # jumps, the three tested cutoffs sit at exact lattice values.
    values = lattice_values(root, [edge], 1, 0, 1, 2, F(1), [F(-1), F(0), F(1)])
    assert values == [F(5, 16), F(11, 16), F(15, 16)]
    two = lattice_values(root, [edge, edge], 2, 0, 2, 1, F(1, 2), [F(0)])
    assert two == [F(3, 4)]
    chain = [Edge((F(-1), F(1)), F(0)), Edge((F(0), F(-1)), F(0))]
    for cap, expected in [(F(0), 0), (F(1, 2), 0), (F(1), 1)]:
        assert lattice_values((F(1), F(0)), chain, 1, 0, 2, 1, F(1), [F(0)], cap) == [expected]
    # Two half-size packets can alternate opening and finishing, at half-width.
    assert lattice_values((F(1), F(0)), chain, 2, 0, 4, 1, F(1), [F(0)], F(1, 2)) == [1]
    assert game_width_cap(F(1, 3), 2, 3, 12) == F(5, 6)
    assert serial_enclosure(F(1), F(4), F(0), 8) == (F(2, 3), F(2, 3))
    assert serial_enclosure(F(0), F(0), F(-1), 8) == (0, 0)
    assert serial_enclosure(F(0), F(1), F(0), 8) == (1, 1)
    low_tail = serial_enclosure(F(1), F(1), F(-1), 8)
    high_tail = serial_enclosure(F(1), F(1), F(1), 8)
    assert low_tail[0] < F(15865, 100000) < low_tail[1]
    assert high_tail == (1 - low_tail[1], 1 - low_tail[0])
    assert enclosure([1, 2], [], [3], 8, 2, F(1), F(-1)) == (0, 0)
    _, edges, data = game_data([1, 1, 1, 1, 2, 5], list(range(64)), [1 << i for i in range(6)])
    assert data["root_variance"] == F(178, 121)
    assert limit_enclosure([1, 1, 1, 1, 2, 5], list(range(64)), [1 << i for i in range(6)],
                           1, 2, F(1, 4), F(0), F(1)) == (0, 1)
    assert any(e.variance == F(490, 363) for e in edges)
    print("Packet counts, hard width, optional completion, rational lattice laws and raw six-symbol root variance passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=argparse.FileType("r"))
    parser.add_argument("--mesh", type=int, default=1, help="packet denominator K")
    parser.add_argument("--resolution", type=int, default=2, help="square root of Rademacher count")
    parser.add_argument("--unit", type=F, default=F(1, 4), help="scalar lattice spacing")
    parser.add_argument("--margin", type=F, default=F(0))
    parser.add_argument("--width", type=F, help="fraction of simultaneously touched, uncertified rows")
    parser.add_argument("--limit-eta", type=F, help="enclose the physical limit using this positive outer slack")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        self_check()
    elif args.table:
        options = dict(K=args.mesh, resolution=args.resolution, unit=args.unit, margin=args.margin, width=args.width)
        table = json.load(args.table)
        if args.limit_eta is None:
            a, b = enclosure(**table, **options)
            target = "finite packet game"
        else:
            a, b = limit_enclosure(**table, **options, eta=args.limit_eta)
            target = "physical limiting success"
        print(json.dumps({"target": target, "lower": str(a), "upper": str(b)}))
    else:
        parser.error("provide a JSON table or --self-check")
