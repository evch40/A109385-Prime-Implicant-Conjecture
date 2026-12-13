# A109385 · Maximal true faces of Boolean functions

This repository contains **partial results** on [Left to Solve A109385](https://lefttosolve.com/p/oeis-a109385). The full conjecture remains open here.

## What Lean proves

For any Boolean truth table f there is a larger or equal true set g, with at least as many prime implicants, satisfying the following condition at **every** false input x.

There is a face H through x whose only false vertex is x. After adding x, H is prime. In two distinct free directions of H, the facets opposite x were already prime before adding x.

Theorem `PrimeImplicants.saturate` establishes this simultaneously at all false inputs in every dimension. Theorem `reduce_paired` reduces the conjecture to tables satisfying this condition.

### Argument

1. Adding x creates exactly the new prime faces through x. An old prime C disappears exactly when the smallest face containing C and x becomes true.
2. Each disappearing prime has a unique larger parent and is a facet of it. If more primes disappear than appear, two distinct old primes must share a parent.
3. Among supersets of the original truth table, maximize the prime count and break ties in favor of more true entries. Adding any remaining false input strictly decreases the count. The two-facet conclusion therefore holds at every remaining hole.

A separate reduction uses both additions and deletions. Every table maximizing the count with the same tie break satisfies the two inequalities in `Stable`. In particular every false vertex of such a table completes a square with three true vertices.

## Build

Use Lean 4.36.0 and run `lake build`. The project uses Lean core. The files include axiom reports for the main theorems.

- [Prime.lean](Prime.lean) defines faces as ternary words, enumerates them without repetitions, and proves the flip identity and stable reduction.
- [Collision.lean](Collision.lean) proves the shared-parent, square and saturation results.
- [check_local.py](check_local.py) checks examples showing the limitations of local optimality. Run with Python 3.10 or later.

## Remaining target

`ConjectureAt n` means every truth table on n bits is dominated in prime count by some symmetric table. The missing implication is symmetric domination for every paired table. The reduction does not establish that implication. The standalone encoding also needs a formal bridge to the [registered Finset model](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a109385.lean) for a site submission. This repository does not contain a complete proof of [R1.H2](https://lefttosolve.com/p/oeis-a109385.R1.H2).
