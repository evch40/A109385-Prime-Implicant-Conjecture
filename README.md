# Prime implicants and the symmetry conjecture

**Evyavan Choudhary** · Electrical engineering student, Georgia Institute of Technology

**Work in progress.** Lean verifies structural reductions. The general extremal conjecture remains unresolved in this project.

[OEIS A109385](https://oeis.org/A109385) · [OEIS A003039](https://oeis.org/A003039) · [First-arrival bound](Arrival.md) · [Left to Solve](https://lefttosolve.com/p/oeis-a109385)

## Question

A prime implicant is a minimal set of input conditions that guarantees a Boolean function outputs 1. For instance, if $f(x,y,z)=x\lor(y\land z)$, the two prime implicants are $x=1$ and $y=z=1$. Geometrically, they are the maximal faces of the Boolean cube on which $f$ is true.

Write $P(f)$ for the number of these faces. A function is symmetric if its output depends only on the number of inputs set to 1. The question is whether, for every $n\geq 1$,

$$
\max_{f\ \mathrm{symmetric}} P(f)
=
\max_{f\ \mathrm{arbitrary}} P(f).
$$

Prime implicants are candidate terms in two-level logic minimization. The conjecture concerns how many candidates can arise in the worst case, not how few gates implement a particular circuit.

## Structural reductions verified in Lean

**Saturation.** For every truth table $f$, [`saturate`](Collision.lean) proves the existence of a table $g$ that retains every true input of $f$ and has $P(g)\ge P(f)$. Every false input $x$ of $g$ then has the following property:

> There is a face $H$ through $x$ whose only false vertex is $x$. Changing that vertex to true makes $H$ prime. In two distinct free directions of $H$, the facets opposite $x$ were already prime before the change.

The proof selects a superset maximizing the prime count, breaking ties by the number of true inputs. Filling any remaining false vertex must then destroy more primes than it creates. Each disappearing prime is a facet of a new parent, so two old primes must share a parent. This is the **paired** condition.

[`reduce_paired`](Collision.lean) shows that it suffices to dominate paired tables by symmetric ones. A second reduction uses both additions and deletions. Its stable tables satisfy the single-vertex inequalities in [`Stable`](Prime.lean), and every false vertex completes a square with three true vertices.

| Formalization | What it establishes |
| :--- | :--- |
| [Prime.lean](Prime.lean) and [Collision.lean](Collision.lean) | Exact gains and losses under a flip, stability, the shared-parent argument and saturation |
| [Endpoints.lean](Endpoints.lean) | An interval representation of faces and an equivalent extremal question restricted to stable, paired tables |
| [ZeroCode.lean](ZeroCode.lean) | A formulation in terms of the false inputs: count maximal faces avoiding this set, with an equivalent condition on its points |
| [Blocks.lean](Blocks.lean) and [Arrival.lean](Arrival.lean) | Projection, disjoint counting, first-arrival bounds and the arithmetic implications used below |

## A separate counting bound

Let $W=\max_{0\le k\le n}2^k\binom nk$, the size of the largest layer of faces classified by how many coordinates they fix. The [first-arrival argument](Arrival.md) gives, for $n\ge4$,

$$
P(f)\leq \left\lfloor\frac{12W}{25}\right\rfloor .
$$

The argument exposes coordinates in a random order. It charges prime faces to the first time that changing at most one exposed bit can force the output to 1. That event occurs at most once along each ordering.

**Verification boundary.** Lean verifies the structural and arithmetic lemmas. [A Python check](verify_arrival.py) exhausts the local truth tables on one and four bits, treating the constant-one case separately. The averaging and assembly of the global bound are written mathematics, not a complete Lean theorem.

## Reproduce the checks

[`lean-toolchain`](lean-toolchain) pins **Lean 4.36.0**. With [elan](https://github.com/leanprover/elan) and Python 3.10+ installed, run from the repository root:

```sh
lake build
python verify_arrival.py
python check_local.py
python check_code.py
```

The Lean project uses core Lean and local modules. [`check_local.py`](check_local.py) examines local optima in dimensions 4–6. [`check_code.py`](check_code.py) compares two code-based constructions in dimensions 13 and 14 with the symmetric maximum. They are finite tests, not counterexamples.

## Remaining step

The central missing inequality is $P(f)\leq\max_{g\ \mathrm{symmetric}} P(g)$ for the restricted class. The counting bound alone is too weak. A submission would also need to connect the local encoding to the [registered Finset statement](https://github.com/lefttosolve2/open-math-agents/blob/506410e2f8936d61d89a4e7861223de6ecbe46af/statements/oeis-a109385.lean). This repository does not prove [the outstanding reduction step](https://lefttosolve.com/p/oeis-a109385.R1.H2).

Evyavan Choudhary directed this investigation with AI assistance in proof development, formalization and computational checks.
