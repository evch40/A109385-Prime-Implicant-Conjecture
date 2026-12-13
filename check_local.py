"""Verify local optima that still require multiple exceptional coordinates."""
from itertools import combinations, product


def verify(n, f, expected, radius, minimum):
    # Each bit of f is the output at one binary assignment.
    faces = []
    for w in product(range(3), repeat=n):
        c = sum(1 << x for x in range(1 << n)
                if all(b == 2 or x >> i & 1 == b for i, b in enumerate(w)))
        faces.append(c)
    parents = {c: [d for d in faces if c & d == c and
                   d.bit_count() == 2 * c.bit_count()] for c in faces}

    def score(g):
        return sum(c & g == c and all(d & g != d for d in parents[c])
                   for c in faces)

    assert score(f) == expected
    for r in range(1, radius + 1):
        for change in combinations(range(1 << n), r):
            g = f ^ sum(1 << x for x in change)
            assert (score(g), g.bit_count()) <= (expected, f.bit_count())

    # A three-true square forces equal oriented values on its missing corner.
    constraints = []
    for c in faces:
        if c.bit_count() == 4 and (f & c).bit_count() == 3:
            x = (c & ~f).bit_length() - 1
            i, j = [i for i in range(n) if c >> (x ^ (1 << i)) & 1]
            constraints.append((i, j, (x >> i ^ x >> j) & 1))
    cost = min(s.bit_count() for s in range(1 << n)
               if any(all((s >> i | s >> j) & 1 or
                          ((t >> i ^ t >> j) & 1) == e
                          for i, j, e in constraints) for t in range(1 << n)))
    assert cost == minimum
    print(f"n={n}, mask={f:#x}, primes={expected}, radius={radius}, exceptions={cost}")


if __name__ == "__main__":
    verify(4, 0x6ff9, 10, 1, 2)
    verify(5, 0xfbe77dfb, 29, 2, 2)
    verify(6, 0xdb7ff7ededdb7ebf, 67, 2, 5)
