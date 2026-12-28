"""Finite checks for Reverse hypercontractivity on sparse slices.

Use Python 3.8 or later with assertions enabled. The checks marked EXACT
use integers and fractions. FLOAT marks numerical regression tests.
The asymptotic and strict inequalities have analytic proofs in the paper.
"""
import itertools as it
import math
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache


def subsets(n, k):
    return [frozenset(a) for a in it.combinations(range(n), k)]


def radial_laplacian(n, i, v):
    """Sum of transposition differences on distance d from a fixed i-set."""
    result = []
    for d in range(i + 1):
        r = 0
        if d:
            r += d * d * (v[d] - v[d - 1])
        if d < i:
            r += (i - d) * (n - i - d) * (v[d] - v[d + 1])
        result.append(r)
    return result


@lru_cache(None)
def radial_heat(n, i):
    """Coefficients by distance of heat in z=exp(-t/original_n).

    Spectral interpolation is only a way of proposing coefficients. We
    separately check the heat equation and initial condition over Q.
    The denominator of time is unchanged for a deleted pair of labels.
    """
    assert 0 <= 2 * i <= n
    powers = [j * (n - j + 1) for j in range(i + 1)]
    result = [dict() for _ in powers]
    for exponent in powers:
        v = [F(1)] + [F(0)] * i
        for other in powers:
            if other != exponent:
                lv = radial_laplacian(n, i, v)
                v = [(x - other * y) / (exponent - other)
                     for x, y in zip(lv, v)]
        assert radial_laplacian(n, i, v) == [exponent * x for x in v]
        for d, x in enumerate(v):
            result[d][exponent] = x
    for d, row in enumerate(result):
        assert sum(row.values()) == int(d == 0)
        assert row[0] == F(1, math.comb(n, i))
    return result


def evaluate(row, z):
    return sum(c * pow(z, e) for e, c in row.items())


def slice_extension():
    """Check the one-element extension as a polynomial at every distance."""
    total = kernels = 0
    for n in range(2, 15):
        for i in range(1, n // 2 + 1):
            full = radial_heat(n, i)
            low = radial_heat(n, i - 1)
            deleted = radial_heat(n - 2, i - 1)
            m = n - i + 1
            left = set(range(i))
            # For fixed endpoints sum over all i choices of each mark.
            # Clearing the prefix probability leaves low + z^n * correction.
            for dist in range(i + 1):
                right = set(range(dist, dist + i))
                rhs = Counter()
                for x, y in it.product(left, right):
                    a, b = left - {x}, right - {y}
                    d = len(a - b)
                    rhs.update(low[d])
                    if x not in b and y not in a:
                        c = n - len(a | b)
                        factor = c * int(x == y) - 1
                        for e, coef in deleted[d].items():
                            rhs[e + n] += factor * coef
                keys = set(rhs) | set(full[dist])
                for e in keys:
                    assert rhs[e] == i * m * full[dist].get(e, 0)
                total += 1
            # Explicit positivity, deleted-kernel bound and stochasticity.
            for z in (F(1, 2), F(9, 10), F(99, 100)):
                for d in range(i):
                    a = set(range(i - 1))
                    b = set(range(d, d + i - 1))
                    cset = set(range(n)) - a - b
                    c = len(cset)
                    base = evaluate(low[d], z)
                    assert base > 0
                    coeff = pow(z, n) * evaluate(deleted[d], z) / base
                    assert 0 < coeff <= pow(z, n - 2 * (i - 1)) < 1
                    kernels += 1
                    # Check the factorization at the upper bound on b.
                    rho = pow(z, n - 2 * (i - 1))
                    rows, cols = Counter(), Counter()
                    vrows, vcols = Counter(), Counter()
                    for x, y in it.product(set(range(n)) - a, set(range(n)) - b):
                        val = F(1, m)
                        if x in cset and y in cset:
                            val += coeff * (c * int(x == y) - 1) / m
                        v = F(1, m) + (val - F(1, m)) / rho
                        assert val > 0 and v >= 0
                        vrows[x] += v
                        vcols[y] += v
                        rows[x] += val
                        cols[y] += val
                    assert len(rows) == len(cols) == m
                    assert set(rows.values()) == set(cols.values()) == {1}
                    assert vrows == rows and vcols == cols
    assert total == 189
    print(f"EXACT  {kernels} conditional matrices at three rational parameters")
    print("EXACT  slice heat ODE and extension, n=2..14,"
          f" {total} distance identities")


def neighbors(alphabet, state):
    for x, y in it.product(state, alphabet - state):
        yield (state - {x}) | {y}


def laplacian_row(alphabet, state):
    """A row of the sum of transposition differences, without 1/n."""
    row = {target: -1 for target in neighbors(alphabet, state)}
    row[state] = -sum(row.values())
    return row


def labelled_operators():
    """Direct exchanges, independently of the radial polynomial calculation."""
    blocks = marked = 0
    for n in range(2, 11):
        ground = frozenset(range(n))
        for i in range(1, n // 2 + 1):
            states = subsets(n, i)
            lower = subsets(n, i - 1)
            full = {s: laplacian_row(ground, s) for s in states}
            for a in lower:
                low = laplacian_row(ground, a)
                for x, y in it.combinations(ground - a, 2):
                    avoid = ground - {x, y}
                    small = laplacian_row(avoid, a)
                    # Restrict the full lower-rank generator to avoiding rows
                    # and columns. The missing neighbors give a killing term.
                    killed = {s: c for s, c in low.items() if s <= avoid}
                    assert killed[a] - small[a] == 2 * (i - 1)
                    killed[a] -= 2 * (i - 1)
                    assert killed == small
                    # Compare linear forms on every basis vector, retaining
                    # signs (ordinary Counter subtraction drops negatives).
                    lhs = Counter(full[a | {x}])
                    lhs.subtract(full[a | {y}])
                    rhs = Counter()
                    for b, c in small.items():
                        weight = c + n * int(b == a)
                        rhs[b | {x}] += weight
                        rhs[b | {y}] -= weight
                    assert all(lhs[t] == rhs[t] for t in set(lhs) | set(rhs))
                    blocks += 1

            # Couple the marked fibers by swapping two labels. Keep counts
            # for each ordered mark pair, including transitions that stay.
            first, last, moving, fiber = (Counter() for _ in range(4))
            for a in states:
                for z, t in it.product(a, ground):
                    b = a if t in a else (a - {z}) | {t}
                    assert t in b
                    first[z, t, a] += 1
                    last[t, z, b] += 1
                    if a != b:
                        moving[a, b] += 1
                for z in a:
                    for b in neighbors(ground - {z}, a - {z}):
                        fiber[a, b | {z}] += 1
            assert first == last
            assert len(moving) == len(states) * i * (n - i)
            assert set(moving.values()) == {1}
            assert F(sum(moving.values()), sum(first.values())) == F(n - i, n)
            for a in states:
                # n times the action on the indicator of label zero.
                assert sum(c for b, c in full[a].items() if 0 in b) == (
                    n * int(0 in a) - i)
                for b in neighbors(ground, a):
                    assert moving[a, b] == 1 and fiber[a, b] == i - 1
            assert sum(fiber.values()) == (i - 1) * len(moving)
            marked += 1
            # Convert the conditional cost sum to the gap-one clock.
            cost = sum(F(n - i, n - i + j) for j in range(1, i + 1))
            scaled = cost / F(i * (n - i), n)
            assert 1 <= scaled <= F(n, n - i)
    print(f"EXACT  {blocks} labelled gradient and killing rows, n=2..10")
    print(f"EXACT  {marked} slices: marked marginals, directed flows and rates")


def close(a, b, tol=1e-10):
    assert math.isclose(a, b, rel_tol=tol, abs_tol=tol), (a, b)


def power_f(r, x):
    return math.expm1(r * math.log(x)) / r if r else math.log(x)


def psi_r(r, x):
    return x - 1.0 - power_f(r, x)


def small_entropy(t):
    """psi(exp(t)), evaluated by its power series near zero."""
    if abs(t) < 0.125:
        return math.fsum((j - 1) * pow(t, j) / math.factorial(j)
                         for j in range(2, 17))
    return t * math.exp(t) - math.expm1(t)


def j_value(r, x):
    if x == 1.0:
        return 0.5 / (1.0 - r)
    s = math.log(x)
    num = small_entropy(r * s) / (r * r) if r else s * s / 2
    return num / ((1 - x) * math.expm1((r - 1) * s))


def scalar_diagnostics():
    for p in (0.2, 0.5, 0.75):
        q, rho = p / (p - 1), 1 - p
        for j in range(-200, 201):
            x = math.exp(j / 20)
            assert psi_r(q, 1 + rho * (x - 1)) <= psi_r(p, x) + 2e-12 * max(1, x)
            assert j_value(0, x) <= 0.5 + 1e-13
        x = 1.01
        assert psi_r(q, 1 + (rho + 0.01) * (x - 1)) > psi_r(p, x)
    for r in (-3.0, -1.0, -0.5, 0.25, 0.5, 0.85):
        x = 1 + math.copysign(0.04, r)
        assert j_value(r, x) > j_value(r, 1.0)
        v = 0.0001
        slope = (j_value(r, 1 + v) - j_value(r, 1 - v)) / (2 * v)
        close(slope / j_value(r, 1.0), r / 6, 2e-8)
    close(j_value(0.0, 2.0), pow(math.log(2.0), 2))
    # The quadratic constraint alone fails away from conjugacy.
    p, q, x = 0.75, 0.5, 2.0
    rho = math.sqrt((1 - p) / (1 - q))
    assert psi_r(q, 1 + rho * (x - 1)) > psi_r(p, x)
    print("FLOAT  conjugate scalar tests, local obstruction and cost expansion")


def boundary(test):
    """Bisection for one specified, monotone, scalar test."""
    low, high = 0.0, 1.0
    assert test(low) and not test(high)
    for _ in range(55):
        mid = (low + high) / 2
        if test(mid):
            low = mid
        else:
            high = mid
    return low


def scalar_contact(p, q):
    """Numerically locate a stationary contact, with a grid bracket."""
    def point(t):
        x = math.exp(t)
        rho = boundary(lambda a: psi_r(q, 1 + a * (x - 1)) <= psi_r(p, x))
        slope = 1 - pow(x, p - 1) - rho * (1 - pow(1 + rho * (x - 1), q - 1))
        return rho, slope

    candidates = [(point(j / 50)[0], j) for j in range(-200, 201) if j]
    _, j = min(candidates)
    left, right = (j - 1) / 50, (j + 1) / 50
    assert point(left)[1] < 0 < point(right)[1]
    for _ in range(42):
        mid = (left + right) / 2
        if point(mid)[1] < 0:
            left = mid
        else:
            right = mid
    x = math.exp(mid)
    rho, slope = point(mid)
    close(slope, 0.0)
    close(psi_r(q, 1 + rho * (x - 1)), psi_r(p, x))
    assert rho < math.sqrt((1 - p) / (1 - q))
    assert min(candidates)[0] >= rho - 1e-12
    return x, rho


def log_binary(r, eps, x, y):
    d = math.log(x / y)
    a = math.log1p(eps * math.expm1(r * d)) / r if r else eps * d
    return math.log(y) + a


def rank_one_diagnostics():
    # Each bisection below tests one two-valued input only. It does not
    # optimize over the inputs on an n-point space.
    pairs = [(0.75, 0.5), (0.5, 0.0), (0.0, -1.0), (-1.0, -3.0),
             (0.5, -0.5), (0.5, -2.0)]
    for p, q in pairs:
        x, rho = scalar_contact(p, q)
        scaled = []
        for n in (128, 512, 2048):
            eps = 1.0 / n
            target = log_binary(p, eps, x, 1.0)

            def test(a):
                common = 1 + (1 - a) * eps * (x - 1)
                rare = common + a * (x - 1)
                return log_binary(q, eps, rare, common) >= target

            finite = boundary(test)
            assert rho < finite < 1
            scaled.append(n * math.log(finite / rho))
            # Evaluate the margin in the rank-one proof in two ways.
            avg = 1 + eps * (x - 1)
            h = math.exp(target) / avg
            u, v = x / avg, 1 / avg
            tu, tv = 1 + rho * (u - 1), 1 + rho * (v - 1)
            lhs = eps * power_f(q, tu) + (1 - eps) * power_f(q, tv) - power_f(q, h)
            rhs = (eps * (psi_r(p, u) - psi_r(q, tu))
                   + (1 - eps) * (psi_r(p, v) - psi_r(q, tv))
                   + power_f(p, h) - power_f(q, h))
            close(lhs, rhs, 1e-13)
            assert lhs > 0
        assert max(scaled) < 1.1 * min(scaled)
    print("FLOAT  six nonconjugate pairs: scalar contacts, binary tests and margins")


def containment_cost(r, eps, x):
    """Closed form for a containment test, extended at r=0 and x=1."""
    if x == 1.0 or not r:
        return j_value(r, x)
    t = r * math.log(x)
    loss = small_entropy(math.log1p(eps * math.expm1(t))) / (eps * small_entropy(t))
    return j_value(r, x) * (1 - loss) / (1 - eps)


def direct_cost(values, edges, n, r):
    """Evaluate the variational quotient from all directed slice edges."""
    size = len(values)
    logs = [math.log(v) for v in values]
    if r == 0:
        m = math.fsum(logs) / size
        numerator = math.fsum(pow(y - m, 2) for y in logs) / (2 * size)
    else:
        h = [pow(v, r) for v in values]
        m = math.fsum(h) / size
        if abs(r) >= 0.01:
            numerator = math.fsum(v * math.log(v / m) for v in h) / (size * r * r)
        else:
            # Subtract the zero-mean linear part before summation.
            numerator = m * math.fsum(small_entropy(math.log(v / m))
                                       for v in h) / (size * r * r)
    energy = math.fsum((values[a] - values[b])
                       * (pow(values[b], r - 1) - pow(values[a], r - 1))
                       for a, b in edges) / (2 * n * size)
    return numerator / energy


def entropy_diagnostics():
    total = 0
    for n, k in ((2, 1), (5, 1), (5, 2), (8, 3), (8, 4)):
        states = subsets(n, k)
        edges = [(i, j) for i, a in enumerate(states)
                 for j, b in enumerate(states) if len(a - b) == 1]
        for r, x in it.product((-3.0, -1.0, -0.1, -1e-5, 0.0, 1e-5, 0.25, 0.75),
                               (0.2, 0.7, 1.1, 2.0, 5.0)):
            values = [x if 0 in a else 1.0 for a in states]
            actual = direct_cost(values, edges, n, r)
            close(actual, containment_cost(r, k / n, x), 1e-8)
            total += 1
        # Entropy chain rule on non-binary inputs. Each state occurs in
        # exactly k of the conditional laws and the mark is uniform.
        def entropy(seq):
            m = math.fsum(seq) / len(seq)
            return math.fsum(v * math.log(v / m) for v in seq) / len(seq)

        g = [1.0 + (sum(pow(v + 1, 3) for v in a) % 23) for a in states]
        fibers = [[v for a, v in zip(states, g) if z in a] for z in range(n)]
        means = [math.fsum(f) / len(f) for f in fibers]
        conditional = math.fsum(m * entropy([v / m for v in f])
                                for m, f in zip(means, fibers)) / n
        close(entropy(g), entropy(means) + conditional)
    print(f"FLOAT  {total} containment quotients and five marked entropy decompositions")


def integral_diagnostics():
    # Finite grids only. Compare the same quadrature for the scalar cost
    # and the largest sampled binary quotient, including zero order.
    grid = [math.exp(j / 32) for j in range(-128, 129)]
    for p, q in ((0.5, -1.0), (0.5, -0.5), (0.5, 0.0), (0.0, -1.0)):
        rho = 1 - p if q == p / (p - 1) else scalar_contact(p, q)[1]
        scalar = []
        samples = [[], []]
        steps = 60
        for i in range(steps + 1):
            r = (q * (steps - i) + p * i) / steps
            scalar.append(max(j_value(r, x) for x in grid))
            for dest, eps in zip(samples, (1 / 64, 1 / 256)):
                dest.append(max(containment_cost(r, eps, x) for x in grid))

        def trap(v):
            return ((p - q) / steps) * (math.fsum(v) - (v[0] + v[-1]) / 2)

        estimate = trap(scalar)
        assert estimate > -math.log(rho)
        diffs = [abs(trap(v) - estimate) for v in samples]
        assert diffs[1] < 0.35 * diffs[0]
    print("FLOAT  four comparisons on fixed grids of inputs and exponents")


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    slice_extension()
    labelled_operators()
    scalar_diagnostics()
    rank_one_diagnostics()
    entropy_diagnostics()
    integral_diagnostics()
    print("PASS   all finite checks")


if __name__ == "__main__":
    main()
