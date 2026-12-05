"""Decide central scheduling advantage for positive, integer-weighted binary tables.

The JSON object has weights, tests, and outputs arrays. Each test is the bit
mask of rows answering true. Each output is the bit mask of rows on which it is
valid. Multiplying rational row masses by a common denominator supplies weights.
"""
import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt


@dataclass
class Entry:
    mass: int
    depth: int
    mean_numerator: int
    min_square: int
    max_square: int
    optimal_children: tuple

    def variances(self):
        return tuple(Fraction(self.mass * square - self.mean_numerator**2,
                              self.mass**2)
                     for square in (self.min_square, self.max_square))


def residual_table(weights, tests, outputs):
    if not weights or any(type(w) is not int or w <= 0 for w in weights):
        raise ValueError("weights must be positive integers")
    root = (1 << len(weights)) - 1
    if any(type(s) is not int or not 0 <= s <= root for s in (*tests, *outputs)):
        raise ValueError("test and output masks must belong to the row universe")

    children = {}
    pending = [root]
    while pending:
        state = pending.pop()
        if state in children:
            continue
        if any(state & output == state for output in outputs):
            children[state] = []
            continue
        moves = []
        for index, mask in enumerate(tests):
            yes = state & mask
            no = state ^ yes
            if yes and no:
                moves.append((index, yes, no))
                pending.extend((yes, no))
        if not moves:
            raise ValueError(f"unresolvable residual mask {state}")
        children[state] = moves

    table = {}
    for state in sorted(children, key=int.bit_count):
        mass = sum(w for i, w in enumerate(weights) if state >> i & 1)
        if not children[state]:
            table[state] = Entry(mass, 0, 0, 0, 0, ())
            continue
        candidates = []
        for index, yes, no in children[state]:
            a, b = table[yes], table[no]
            child_mean = a.mean_numerator + b.mean_numerator
            shift = mass + 2 * child_mean
            candidates.append((mass + child_mean, 1 + max(a.depth, b.depth),
                               shift + a.min_square + b.min_square,
                               shift + a.max_square + b.max_square,
                               index, yes, no))
        best = min(c[0] for c in candidates)
        optimal = [c for c in candidates if c[0] == best]
        table[state] = Entry(mass, min(c[1] for c in candidates), best,
                             min(c[2] for c in optimal), max(c[3] for c in optimal),
                             tuple(c[4:] for c in optimal))

    return root, table


def sqrt_bounds(value, bits=64):
    """Enclose the root of a nonnegative rational between dyadics."""
    scale = 1 << bits
    scaled = value * scale**2
    floor = isqrt(scaled.numerator // scaled.denominator)
    ceil = floor if floor**2 == scaled else floor + 1
    return Fraction(floor, scale), Fraction(ceil, scale)


def bank_savings(table, reachable, root_min, root_max):
    """Rational certificates for the first-order number of probes saved per sqrt(width)."""
    # Archimedes' bounds 3 < pi < 22/7 suffice for the common Gaussian factor.
    gaussian_lower = sqrt_bounds(Fraction(7, 11))[0]
    gaussian_upper = sqrt_bounds(Fraction(2, 3))[1]
    root_product_upper = sqrt_bounds(root_min * root_max)[1]
    best, choice = Fraction(0), None
    max_variance = Fraction(0)
    for state in reachable:
        low, high = table[state].variances()
        max_variance = max(max_variance, high)
        numerator = root_min * high - root_max * low
        if numerator <= 0:
            continue
        denom = root_product_upper * (sqrt_bounds(low)[1] + sqrt_bounds(high)[1])
        certified = gaussian_lower * numerator / denom
        if certified > best:
            best, choice = certified, state
    ceiling = 2 * gaussian_upper * root_max * sqrt_bounds(max_variance)[1] / root_min
    return best, ceiling, choice


def decide(weights, tests, outputs, width_saving=False):
    root, table = residual_table(weights, tests, outputs)
    base = table[root]
    mean = Fraction(base.mean_numerator, base.mass)
    lower, upper = base.variances()
    report = dict(mean=str(mean), exact_depth=base.depth, lower_variance=str(lower),
                  upper_variance=str(upper), residual_states=len(table))
    if mean == base.depth:
        return dict(report, decision="serial limit", boundary="A=D")

    parents = {root: None}
    pending = [root]
    witness = None
    while pending:
        state = pending.pop()
        low, high = table[state].variances()
        if high * lower > low * upper and witness is None:
            witness = state
        for index, yes, no in table[state].optimal_children:
            for answer, child in ((True, yes), (False, no)):
                if child not in parents:
                    parents[child] = (state, index, answer)
                    pending.append(child)
    report["optimally_reachable_states"] = len(parents)
    if witness is None:
        if width_saving:
            report["width_saving_lower"] = report["width_saving_upper"] = "0"
        return dict(report, decision="serial limit")
    if width_saving:
        lo, hi, witness = bank_savings(table, parents, lower, upper)
        report.update(width_saving_lower=str(lo), width_saving_upper=str(hi))
    low, high = table[witness].variances()
    path = []
    state = witness
    while parents[state] is not None:
        state, index, answer = parents[state]
        path.append((index, answer))
    return dict(report, decision="strict advantage", witness_mask=witness,
                witness_variances=[str(low), str(high)], optimal_path=path[::-1])


def self_check():
    tests = tuple(range(64))
    outputs = tuple(1 << i for i in range(6))
    for k, expected, variances in (
        (4, "serial limit", ("6/25", "46/25")),
        (5, "strict advantage", ("178/121", "222/121")),
    ):
        result = decide([1, 1, 1, 1, 2, k], tests, outputs)
        assert result["decision"] == expected
        assert (result["lower_variance"], result["upper_variance"]) == variances
        assert result["exact_depth"] == 3
        if k == 5:
            assert result["witness_mask"] == 31
            assert result["witness_variances"] == ["2/9", "8/9"]
        print(json.dumps(result, sort_keys=True))
    assert decide([1, 1], [1], [1, 2])["decision"] == "serial limit"
    assert decide([1, 4], [], [3])["exact_depth"] == 0


    strict = decide((1, 1, 1, 1, 2, 5), tests, outputs, width_saving=True)
    lo, hi = map(Fraction, (strict["width_saving_lower"], strict["width_saving_upper"]))
    assert 0 < lo < hi and strict["witness_mask"] == 31
    equal = decide((1, 1, 1, 1, 2, 4), tests, outputs, width_saving=True)
    assert equal["width_saving_lower"] == equal["width_saving_upper"] == "0"

    for denominator in (4, 8, 32, 128):
        p = Fraction(1, denominator)
        rare = decide((5 * (denominator - 1), 2, 1, 1, 1), range(32),
                      [1 << i for i in range(5)], width_saving=True)
        assert Fraction(rare["lower_variance"]) == 4*p*(1-p)
        assert Fraction(rare["upper_variance"]) == 4*p*(1-p) + 4*p/5
        assert Fraction(rare["width_saving_lower"]) > Fraction(3, 5)

    # Compare against every complete pruned depth vector, retaining the actual
    # root choices on minimizers independently of the moment recurrence.
    from functools import cache
    from itertools import product

    def literal(weights, tests, outputs):
        @cache
        def profiles(state):
            if any(state & output == state for output in outputs):
                return [((0,) * len(weights), ())]
            result = []
            for mask in tests:
                yes, no = state & mask, state & ~mask
                if not yes or not no:
                    continue
                for (left, _), (right, _) in product(profiles(yes), profiles(no)):
                    depths = tuple(1 + (left[i] if yes >> i & 1 else right[i])
                                   if state >> i & 1 else 0 for i in range(len(weights)))
                    result.append((depths, (yes, no)))
            return result

        @cache
        def extrema(state):
            mass = sum(w for i, w in enumerate(weights) if state >> i & 1)
            rows = [(sum(w * d for w, d in zip(weights, ds)),
                     sum(w * d * d for w, d in zip(weights, ds)), move)
                    for ds, move in profiles(state)]
            minimum = min(m for m, _, _ in rows)
            best = [(Fraction(s, mass) - Fraction(m, mass)**2, move)
                    for m, s, move in rows if m == minimum]
            return min(v for v, _ in best), max(v for v, _ in best), set(
                s for _, move in best for s in move)

        root = (1 << len(weights)) - 1
        low, high, _ = extrema(root)
        todo, seen = [root], set()
        while todo:
            state = todo.pop()
            if state not in seen:
                seen.add(state)
                a, b, targets = extrema(state)
                if b * low > a * high:
                    return "strict advantage"
                todo.extend(targets)
        return "serial limit"

    count = 0
    for extra in range(1, 15):
        for outputs in ((1, 2, 4, 8), (3, 5, 10, 12), (1, 6, 12)):
            for weights in ((1, 1, 1, 1), (1, 1, 2, 3), (2, 3, 4, 4)):
                tests = (3, 5, extra)
                assert decide(weights, tests, outputs)["decision"] == literal(weights, tests, outputs)
                count += 1
    print(f"Matched literal complete-tree enumeration on {count} four-atom tables.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=argparse.FileType("r"))
    parser.add_argument("--width-saving", action="store_true",
                        help="include rational lower and upper bounds on the small-width coefficient for A<D")
    parser.add_argument("--self-check", action="store_true")
    args = parser.parse_args()
    if args.self_check:
        self_check()
    elif args.table:
        print(json.dumps(decide(**json.load(args.table), width_saving=args.width_saving), indent=2))
    else:
        parser.error("provide a JSON table or --self-check")
