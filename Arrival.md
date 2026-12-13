# First-arrival bound for arbitrary Boolean functions

For $n\ge4$ put $W_k=2^k\binom nk$ and $W=\max_k W_k$. Write $p_k$ for the fraction of the $W_k$ faces fixing $k$ bits that are prime. For every nonconstant function,

$$24\sum_{k=1}^n p_k+\sum_{k=3}^{n-1}p_k\le12.$$

Consequently the total number of prime implicants is at most $\lfloor12W/25\rfloor$. This is a partial upper bound. It does not resolve A109385. No claim of literature priority is made.

## First arrival

Choose a uniform random coordinate permutation and an independent uniform bit string $x$. A prefix of length $j$ is reached if its assignment can be changed in at most one place to make it force the function to 1, independently of the remaining bits. Once reached, longer prefixes stay reached. Write $H_j$ for the probability of being reached.

Take consecutive positions $a+1,\ldots,a+t$, where $t=1$ or $4$. Condition on the set of earlier coordinates, their assigned values, and the unordered set of block coordinates. The block order and bits are still uniform. Define $g$ on this block by fixing the earlier values and universally quantifying all bits after the block.

Call the prefix active if some global prime fixes every earlier coordinate with these values and at least one more coordinate. An active prefix cannot have been reached. Indeed, if the earlier values already force 1, the prime is redundant. If switching one of them forces 1, then freeing that bit in the prime would leave a true face, also impossible.

For an active prefix every block assignment within distance one of the true set of $g$ makes the longer prefix reached. Thus the conditional probability of a first arrival in the block is at least $|N(g)|/2^t$, where $N$ is the closed distance-one neighborhood. No independence between successive blocks is required.

## Charging prime faces

At position $a+r$ consider the event that precisely the first $a+r$ coordinates fixed to the corresponding values of $x$ constitute a prime. Its unconditional probability is $p_{a+r}$. If the prefix is inactive this event is impossible. Otherwise such a prime projects to a prime of $g$ fixing $r$ coordinates, because freeing a block literal locally would free it globally. Distinct such primes give distinct projections. Writing $c_r$ for the number of local primes fixing $r$ bits, the conditional event probability is at most

$$c_r/(2^r\binom tr).$$

The local inequality for $t=4$ is

$$24c_1+8c_2+7c_3+12c_4\le 6|N(g)|.$$

For $t=1$ it is $12c_1\le6|N(g)|$. The independent integer check in `verify_arrival.py` enumerates the entire local truth-table space. A face is maximal iff each immediate parent fails to be true. Constant one has only a codimension-zero prime. These are fixed local lemmas for all dimensions, with no enumeration in $n$.

Dividing by $6\cdot 2^t$ and averaging yields

$$2\sum_{r=1}^t p_{a+r}+\mathbf1_{t=4}\,p_{a+3}/3\le H_{a+t}-H_a,$$

with the extra term omitted for a singleton. The right side telescopes along any partition into these blocks and totals at most one.

## Four offsets

For each residue modulo four, use a four-position block $[k-2,k+1]$ for every $3\le k\le n-1$ in that residue. Fill uncovered positions by singletons. The four inequalities added together give the claim after multiplication by three. At the exceptional indices $1,2,n$ the widths are at most $24W/25$ by comparing $W_1,W_2$ to $W_3$ and $W_n$ to $W_{n-1}$. Multiply the claimed inequality by $W/25$ to bound the total. Constants satisfy the resulting bound separately.

## Verification boundary

`Blocks.lean` verifies the separation, projection and disjoint charging lemmas. `Arrival.lean` verifies first arrival, the discrete budget, and the final arithmetic implications. The local inequality uses Python. The permutation averaging, its link to local counting, and the assembly of the proof are written mathematics. The global numerical bound is not a fully kernel-checked theorem.

Run `lake build` and `python verify_arrival.py` with the updated Lake roots. The bound remains of order $3^n/\sqrt n$. A route to the conjecture would need a further factor of order $\sqrt n$, not just another constant improvement.
