"""Numerically bracket two finite reliability values using independent work and price grids."""
from functools import lru_cache
from math import exp, inf, log


def kl_ber(q, p):
    first = q * log(q / p) if q else 0
    second = (1 - q) * log((1 - q) / (1 - p)) if q < 1 else 0
    return first + second


def lower_hull(values):
    vertices = []
    for j, v in enumerate(values):
        while len(vertices) >= 2:
            x, y = vertices[-2:]
            if (values[y] - values[x]) * (j - y) < (v - values[y]) * (y - x):
                break
            vertices.pop()
        vertices.append(j)
    result = values.copy()
    for x, y in zip(vertices, vertices[1:]):
        for j in range(x + 1, y):
            result[j] = values[x] + (j - x) * (values[y] - values[x]) / (y - x)
    return result


def compare(weights, labels, tests, target, work_mesh, price_mesh=64, last_price=64):
    prices = [j / price_mesh for j in range(last_price * price_mesh + 1)]

    @lru_cache(None)
    def visit(rows):
        if len({labels[i] for i in rows}) == 1:
            return 0, [0.0], [0.0] * len(prices)
        mass = sum(weights[i] for i in rows)
        controls = []
        depth = inf
        obstacles = [inf] * len(prices)
        for test in tests:
            y = tuple(i for i in rows if i in test)
            n = tuple(i for i in rows if i not in test)
            if not y or not n:
                continue
            p = sum(weights[i] for i in y) / mass
            dy, cy, vy = visit(y)
            dn, cn, vn = visit(n)
            depth = min(depth, 1 + max(dy, dn))
            controls.append((p, cy, cn))
            for j, price in enumerate(prices):
                v = price + log(p * exp(vy[j]) + (1 - p) * exp(vn[j]))
                obstacles[j] = min(obstacles[j], v)
        upper = [0.0] * (1 + depth * work_mesh)
        for p, cy, cn in controls:
            forced = [inf] * len(upper)
            for i, ey in enumerate(cy):
                for j, en in enumerate(cn):
                    delta = i - j
                    unnorm = p * exp(-ey)
                    z = unnorm + (1 - p) * exp(-en)
                    q0 = unnorm / z
                    baseline = -log(z)
                    cap = min(len(forced) - 1, work_mesh + max(i, j))
                    for target_index in range(cap + 1):
                        request = target_index - work_mesh
                        if j + delta * q0 >= request:
                            value = baseline
                        elif delta:
                            q = (request - j) / delta
                            value = kl_ber(q, p) + q * ey + (1 - q) * en
                        else:
                            continue
                        forced[target_index] = min(forced[target_index], value)
            upper = [max(a, b) for a, b in zip(upper, forced)]
        return depth, upper, lower_hull(obstacles)

    depth, work, price = visit(tuple(range(len(weights))))
    i = round(work_mesh * target)
    assert abs(i / work_mesh - target) < 1e-12
    lo = max(t * target - v for t, v in zip(prices, price))
    hi = work[i]
    assert lo <= hi + 1e-10
    return lo, hi, depth, visit.cache_info().currsize


def main():
    # Identifying one of three symbols, with tail equal to a fair binomial.
    triple = [{i} for i in range(3)]
    lo, hi, depth, visited = compare([3, 2, 1], range(3), triple, 1.9, 10)
    analytic = kl_ber(0.9, 0.5)
    assert lo <= analytic + 1e-10 and abs(hi - analytic) < 1e-10
    print(f"Three symbols: price {lo:.10f}, entropy {hi:.10f}, analytic {analytic:.10f}.")
    labels = [bool(i & 16 and (987 >> (i % 16)) & 1) for i in range(32)]
    tests = [set(i for i in range(32) if i & (1 << q)) for q in range(5)]
    for mesh in (9, 18):
        lo, hi, depth, visited = compare([1] * 32, labels, tests, 35 / 9, mesh)
        assert -log(9 / 16) < lo <= hi < 0.60
        print(f"Five fair bits, work mesh 1/{mesh}: price {lo:.10f}, entropy {hi:.10f}, "
              f"exact depth {depth}, {visited} residuals.")


if __name__ == "__main__":
    main()
