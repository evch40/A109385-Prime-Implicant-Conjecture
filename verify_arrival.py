"""Exact certificate for the fixed local inequality used in Arrival.md."""
from itertools import product
from math import comb

def verify(t):
    # A face is a mask of vertices. Value 2 in a word means free.
    faces = {}
    for word in product((0, 1, 2), repeat=t):
        mask = sum(1 << v for v in range(1 << t)
                   if all(b == 2 or v >> i & 1 == b for i,b in enumerate(word)))
        faces[mask] = t - word.count(2)
    above = {c: [d for d in faces if c & d == c and faces[d] + 1 == faces[c]]
             for c in faces}
    weights = {r: (12 + 2 * (t == 4 and r == 3)) * 2**(t-r) // comb(t,r)
               for r in range(1,t+1)}
    assert all(weights[r] * comb(t,r) == (12 + 2*(t==4 and r==3))*2**(t-r)
               for r in weights)
    limit = 1 << (1 << t)
    for f in range(limit-1):  # constant one has no positive-codimension prime
        cost = sum(weights[r] for c,r in faces.items()
                   if r and f & c == c and all(f & d != d for d in above[c]))
        near = f
        for v in range(1 << t):
            if f >> v & 1:
                for i in range(t):
                    near |= 1 << (v ^ (1 << i))
        if cost > 6 * near.bit_count():
            raise AssertionError((t, f, cost, near))
    print(f"t={t}: {limit-1} tables checked, constant one trivial, weights {weights}")

if __name__ == "__main__":
    verify(1)
    verify(4)
