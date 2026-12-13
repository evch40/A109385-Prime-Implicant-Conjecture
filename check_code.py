"""Independent bit-parallel test of a nonlinear code construction for A109385.
Pure Python 3.10+. The two examples are not counterexamples.
"""
from itertools import product
from math import comb


def centers(n):
    gray = (0, 1, 3, 2)
    for a, b, c, d in product(range(4), repeat=4):
        digits = (a, b, c, d, 2*a+b+c+d, a+2*b-c+d, a+b+2*c-d, a-b+c+2*d)
        word = sum(gray[v % 4] << (14-2*i) for i, v in enumerate(digits))
        if word % (1 << (16-n)) == 0:
            yield word >> (16-n)


def profile(n, zeros):
    # Bit x represents the interval [x,x|free], with x & free == 0.
    size = 1 << n
    allbits = (1 << size)-1
    masks = range(size)
    true = [0]*size
    true[0] = allbits ^ sum(1 << x for x in zeros)
    low = {1 << i: allbits // (1 + (1 << (1 << i))) for i in range(n)}
    for free in range(1, size):
        bit = free & -free
        child = true[free ^ bit]
        true[free] = child & (child >> bit) & low[bit]
    counts = [0]*(n+1)
    for free in masks:
        maximal = true[free]
        for bit in low:
            if not free & bit:
                parent = true[free | bit]
                maximal &= ~(parent | (parent << bit))
        counts[free.bit_count()] += maximal.bit_count()
    return counts


def symmetric(n):
    best = [0, 0]
    for b in range(n+1):
        best.append(max(best[-1], max(best[a]+comb(n,b)*comb(b,a)
                                      for a in range(b+1))))
    return best[-1]


if __name__ == "__main__":
    for n in (13, 14):
        code = list(centers(n))
        zeros = {x for x in range(1 << n)
                 if min((x ^ y).bit_count() for y in code) in (1,5)}
        counts = profile(n, zeros)
        print(n, len(code), len(zeros), counts, sum(counts), symmetric(n))
