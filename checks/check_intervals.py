"""Exact, dependency-free checks for the interval problem.

For a finite union C and a fixed center x, the covered mass is piecewise
linear as a function of r, with breakpoints |x-e| at endpoints e of C.
On each piece the average is a+b/r. Its maximum can be tested at those
breakpoints. A point inside a component has a small-radius average of 1.
For a fixed endpoint e, write z=2*x. Then r=|z-2*e|/2, and the window
has endpoints e and z-e. The inequality for this window varies linearly
between z=e+f, where f runs over endpoints. This supplies a second algorithm
independent of the formulas used in the paper. Singleton differences do
not affect the check of total length. Arithmetic uses integers and Fraction.

Usage: python check_intervals.py [--full]
The grid checks are finite tests; the proof over the reals is in the notes.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
import sys


def union(blocks):
    result = []
    for l, r in sorted(blocks):
        if r <= l:
            continue
        if result and l <= result[-1][1]:
            result[-1] = (result[-1][0], max(r, result[-1][1]))
        else:
            result.append((l, r))
    return result


def length(A):
    return sum((r-l for l, r in A), F(0))


def direct(A, alpha):
    """Compute the halo up to a finite set without using the block lemma."""
    A = union(A)
    scale = lcm(*(F(x).denominator for seg in A for x in seg))
    segs = [(int(l*scale), int(r*scale)) for l, r in A]
    ends = [x for seg in segs for x in seg]
    n, d = alpha.numerator, alpha.denominator
    mass = sum(b-a for a, b in segs)
    def prefix(t):
        return sum(max(0, min(t, r)-l) for l, r in segs)
    # y is the moving opposite endpoint. x=(e+y)/2.
    grid = [ends[0] - d*mass//n - 1, *ends, ends[-1] + d*mass//n + 1]
    sums = [prefix(y) for y in grid]
    out = []
    for e, me in zip(ends, sums[1:-1]):
        score = [d*abs(my-me) - n*abs(y-e) for y, my in zip(grid, sums)]
        for lo, hi, a, b in zip(grid, grid[1:], score, score[1:]):
            if max(a, b) < 0:
                continue
            if min(a, b) < 0:
                crossing = F(a*hi-b*lo, a-b)
                if a < 0:
                    lo = crossing
                else:
                    hi = crossing
            if lo < hi:
                out.append((F(lo+e, 2*scale), F(hi+e, 2*scale)))
    return union(out)


def blocks(A, alpha):
    """Geometric formulas from the notes, including the high-density regime."""
    A = union(A)
    result = list(A)
    for i, (l, _) in enumerate(A):
        for j in range(i, len(A)):
            r = A[j][1]
            m = length(A[i:j+1])
            if alpha <= F(1, 2):
                radius = m/(2*alpha)
                result.append((r-radius, l+radius))
            else:
                radius = (r-l-m)/(2*(1-alpha))
                result.append((l+radius, r-radius))
    return union(result)


def example(a, b, c, g, h):
    return [(0, a), (a+g, a+g+b), (a+g+b+h, a+g+b+h+c)]


def extremizer(alpha):
    if alpha <= F(1, 2):
        t = 1/(2*alpha)
        if t <= 2:
            a, b, c = 1/(2*(t+1)), t/(2*(t+1)), F(1, 2)
            u, v = b, t/2
        else:
            a = b = c = F(1, 3)
            u = v = t/3
        return example(a, b, c, u+(t-1)*(a+b), v+(t-1)*(b+c))
    k = 1/(2*(1-alpha))
    if k*k <= 2:
        D = 2*k*k+3*k-1
        return example(k/D, (k*k+k-1)/D, k*(k+1)/D, 1/D, (k+1)/D)
    return example(F(1, 3), F(1, 3), F(1, 3), 1/(3*k), 1/(3*k))


def sharp(alpha):
    if alpha <= F(1, 2):
        t = 1/(2*alpha)
        return 2*t-1 + max(2*t/3, t*(t+2)/(2*(t+1)))
    k = 1/(2*(1-alpha))
    return 1 + max(2/(3*k), (k+2)/(2*k*k+3*k-1))


def check(A, alpha, must_attain=False):
    first, second = direct(A, alpha), blocks(A, alpha)
    assert first == second, (A, alpha, first, second)
    ratio = length(first)/length(union(A))
    bound = sharp(alpha)
    assert ratio <= bound, (A, alpha, ratio, bound)
    assert not must_attain or ratio == bound, (A, alpha, ratio, bound)
    return ratio


def run(full=False):
    if not __debug__:
        raise SystemExit("Please run without -O. Assertions perform the checks.")
    A = [(0, 4), (15, 21), (44, 54)]
    alpha = F(1, 3)
    assert direct(A, alpha) == [(-2, 59)]
    assert check(A, alpha, True) == F(61, 20)
    print("Exact example:", A, "-> [(-2, 59)], ratio = 61/20")
    # A small gap, a large gap, a gap that touches, and two separated intervals.
    samples = [
        [(0, 7)], [(0, 2), (7, 9)], [(0, 4), (4, 9), (18, 19)],
        [(0, 1), (2, 20), (21, 25)], [(0, 1), (99, 102), (1001, 1005)],
        [(0, 1), (9, 56), (86, 89)], [(0, 4), (5, 6), (12, 18)]]
    thresholds = sorted({F(i, j) for j in range(2, 51 if full else 20) for i in range(1, j)})
    for t in thresholds:
        assert length(extremizer(t)) == 1
        check(extremizer(t), t, True)
        for S in samples:
            check(S, t)
    print(f"Sharp examples at {len(thresholds)} rational thresholds checked.")
    print(f"Additional endpoint and spacing tests: {len(samples)*len(thresholds)}.")
    levels = [F(1, 3), F(1, 2), F(3, 5), F(2, 3), F(1, 4)]
    if full:
        levels += [F(1, 8), F(3, 11), F(5, 12), F(11, 20), F(64, 99), F(9, 10)]
    count = 0
    for a,b,c in product(range(1, 6 if full else 4), repeat=3):
        for g,h in product(range(0, 11 if full else 6), repeat=2):
            for alpha in levels:
                check(example(a, b, c, g, h), alpha)
                count += 1
    print(f"Exact comparisons on grid: {count}. All checks passed.")


if __name__ == "__main__":
    run("--full" in sys.argv)
