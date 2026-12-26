# Jabin and Wang on quantitative propagation of chaos

This Lean 4 project formalizes results from Pierre-Emmanuel Jabin and Zhenfu Wang,
“Quantitative estimates of propagation of chaos for stochastic systems with
$W^{-1,\infty}$ kernels,” *Inventiones Mathematicae* **214** (2018), 523–591.

[Journal article](https://doi.org/10.1007/s00222-018-0808-y) · [Preprint](https://arxiv.org/abs/1706.09564v3)

The project covers Lemmas 6–11 and the exponential estimates in
[Theorem 3](JabinWang/Theorem3AE.lean) and [Theorem 4](JabinWang/Theorem4.lean).
The statements specify how self-interactions are controlled. The numbering
follows the preprint. The main propagation of chaos theorem remains open here.

## Build

Install [Elan](https://github.com/leanprover/elan), then run these commands
from the repository root.

```sh
lake exe cache get
lake build
lake test
```

The toolchain and Mathlib versions are pinned to v4.24.0. Import
`JabinWang` to use the library. If the default cache is unavailable, run
`USE_FRO_CACHE=1 lake exe cache get` to use Mathlib's alternate cache.
The [test target](Checks.lean) checks boundary cases and prints the axiom
dependencies of the main results.

## Section 3

The following results have Lean proofs. All names are in the `JabinWang` namespace.

| Paper | Lean result | Content |
| --- | --- | --- |
| Lemma 6 | [`choose_le_exp_div`](JabinWang/Exponential.lean) | Bound a binomial coefficient using a term of the exponential series. |
| Lemma 7 | [`card_positiveTuple`](JabinWang/Compositions.lean) | Count ordered compositions into positive parts. |
| Lemma 8 and (47) | [`card_multiplicity_eq_factorial`, `sum_multinomial`](JabinWang/Multinomial.lean) | Count words with given multiplicities, then sum over all signatures. |
| (48) | [`MultiIndex`, `multiplicity`, `effective`](JabinWang/MultiIndex.lean) | Represent words, their multiplicity vector and the set with no singleton labels. |
| Lemma 9 and (49) | [`card_effective_le_sum`, `sum_le_floor_bound`](JabinWang/Counting.lean), [`card_effective_le_exp`](JabinWang/EffectiveBound.lean) | Bound the number of effective words by counting supports. |

The paper numbers positions and labels starting at one. In Lean, a word is a
function `Fin p → Fin q`. A label is a singleton when its fiber has cardinality
one. Each label used by an effective word occupies at least two positions,
so the support has size at most $\lfloor p/2\rfloor$. The final bound in
(49) uses real powers and also covers odd lengths.

## Theorem 3 and Section 4

Let $X_1,\ldots,X_N$ be independent with common probability law $\mu$.
Fix a particle $a$ and set

$$
Z_a = \frac{1}{N}\left(\sum_{i=1}^N \psi(X_a,X_i)\right)^2.
$$

For a jointly measurable kernel with $|\psi|\leq B$ everywhere and
$\int\psi(z,y)\,d\mu(y)=0$ for every $z$, the Lean theorem
[`interactionEnergy_exp_bound`](JabinWang/Theorem3.lean) proves integrability
and the uniform estimate

$$
\mathbb{E}\exp(Z_a) \leq \frac{1}{1-(eB)^2} \qquad (eB<1).
$$

At $B<1/(2e)$, [`theorem3_pointwise`](JabinWang/Theorem3.lean) gives
$4/3$ as an upper bound for the exponential integral in (22). The result
works on any probability space. The argument uses a different count from (53)–(54).

1. [Expand the moment](JabinWang/Expansion.lean) of order $k$ into words of
   length $2k$. Each product has absolute value at most $B^{2k}$.
2. [Integrate out a singleton](JabinWang/Cancellation.lean) using Fubini.
   Only the distinguished label $a$ may occur exactly once.
3. [Count supports](JabinWang/Distinguished.lean). If $s$ labels occur, then
   $2s\le 2k+1$, so $s\le k$. When $k\le N$, extend each support to a set of
   size $k$. This covers all surviving words by at most $\binom Nk k^{2k}$
   choices. For $k>N$, use the count $N^{2k}$ of all words.
4. [Normalize both counts](JabinWang/MomentBound.lean) to get
   $\mathbb E[Z_a^k]/k!\le ((eB)^2)^k$. [Integrate the exponential series](JabinWang/ExponentialMoment.lean)
   using this summable majorant.

### Almost-everywhere bounds and self-interaction

[`theorem3_eq22`](JabinWang/Theorem3AE.lean) recovers the constant in (22)
with the following hypotheses on a jointly measurable kernel. The same
hypotheses give the bound $4/3$ in [`theorem3_ae`](JabinWang/Theorem3AE.lean).

- $0\le B<1/(2e)$.
- $|\psi(z,y)|\le B$ for $\mu\otimes\mu$-almost every pair.
- $|\psi(z,z)|\le B$ for $\mu$-almost every $z$.
- The integral of $\psi(z,\cdot)$ against $\mu$ vanishes for $\mu$-almost every $z$.

The [representative lemma](JabinWang/Representative.lean) constructs a bounded
centered kernel agreeing with the given kernel under both laws. The
[two-coordinate marginal](JabinWang/Coordinates.lean) transfers this agreement
to distinct particles. Self-interaction uses the diagonal bound separately.

For an atomless law on the real line, the kernel $\psi(z,y)=\mathbf{1}_{y=z}$
vanishes almost everywhere under the product law. Every row has mean zero.
For $N=1$, however, $Z_1=1$ and the exponential integral is $e$, exceeding the
constant $2$ obtained by substituting $B=0$ in (22). [Checks.lean](Checks.lean)
verifies this example and explains why a choice of representative matters.

## Theorem 4 and Section 5

### Exponential bound

[`JabinWang.theorem4`](JabinWang/Theorem4.lean) proves (25) for independent
particles with any common probability law $\mu$. Write

$$
g(x)=\sup_z|\varphi(x,z)|,\qquad
B=\sup_{q\ge1}\frac{\|g\|_{L^q(\mu)}}{q},\qquad
S_N=\frac1N\sum_{i,j=1}^N\varphi(X_i,X_j).
$$

The kernel is jointly measurable and satisfies both identities in (24).
For every fixed second argument the first-variable mean is zero, and for
every fixed first argument the second-variable mean is zero. The Lean
statement makes the following conventions explicit.

- The supremum defining $g$ is over **all** second arguments. For almost every
  $x$, the row is bounded, so this supremum also controls $\varphi(x,x)$.
  A product-almost-everywhere bound alone need not control the diagonal.
- The row supremum is almost everywhere strongly measurable. The supremum
  defining $B$ ranges over real exponents and is finite. Lean checks finiteness
  in the extended nonnegative reals before converting the rate to a real number.

With the constant from page 45, for every $N\ge1$,

$$
\gamma=(1600^2+36e^4)B^2<1
\quad\Longrightarrow\quad
\mathbb E\left[\exp(S_N)\right]\le \frac{2}{1-\gamma}.
$$

### Cancellation and counting

A term in the expansion of order $p$ is indexed by two words $I,J$ of length
$p$. For each particle $\ell$, write $a_\ell$ and $b_\ell$ for its left and right
multiplicities. The pair is [compatible](JabinWang/PairIndex.lean) when
$a_\ell+b_\ell\ne 1$ for every label. A self-interaction uses the same label twice.

- [Lemma 10](JabinWang/DoubleCancellation.lean) uses the two identities in (55)
  to integrate out a particle that appears once. It works before any relabeling.
  Compatibility is necessary for a nonzero integral and does not guarantee it.
- [Lemma 11](JabinWang/RightWordEstimate.lean) counts right words for a fixed
  left word of length $2k$. With $m$ left singletons, there are at most
  $d=\lfloor(2k-m)/2\rfloor$ new labels. The [finite count](JabinWang/RightWords.lean)
  is at most $\binom{N}{d}(2k)^{2k}$. For $1\le k$ and $2k\le N$ this gives
  $(4e)^k N^{k-m/2} k^{k+m/2}$.
- [Small examples](Checks/PairIndex.lean) test both cancellation directions,
  loops, reversed edges, zero-length words and exact counts.

For the moment bound, we [count both words together](JabinWang/WeightedPairs.lean).
Their union uses at most $p$ labels since every used label occurs at least
twice among the $2p$ positions. Cover this union by a set of size
$r=\min(N,p)$. On each such set there are at most $r^p$ right words. The
[left signatures](JabinWang/SignatureCount.lean) number at most $4^p$, and
Lemma 8 bounds the total weight of each signature by $p!$. Consequently

$$
\sum_{(I,J)\,\mathrm{compatible}} \prod_\ell a_\ell!
\le \binom{N}{r} r^p p!\,4^p \le N^p p!\,(4e)^p .
$$

### From the count to the exponential integral

[Expand the power](JabinWang/PairExpansion.lean) and remove the incompatible
pairs. For a fixed surviving pair, the [product-law estimate](JabinWang/PairEnvelope.lean)
in (62) bounds its absolute integral by the product of the moments of $g$
at the left multiplicities. The [one-particle bound](JabinWang/EnvelopeMoments.lean)
is $\int g^n\,d\mu\le(eB)^n n!$. Summing the resulting weights gives

$$
\frac{\mathbb{E}[S_N^p]}{p!}\le (4e^2 B)^p.
$$

This one count covers both ranges in the paper. The Lean result
[`propositions4_5`](JabinWang/Theorem4.lean) recovers both stated constants.
The [even-moment argument](JabinWang/EvenExponential.lean) proves (56) by
integrating the series for $\cosh$ and using $\exp(t)\le2\cosh(t)$.

For applications, [`theorem4_of_envelope`](JabinWang/Theorem4.lean) allows
any nonnegative envelope satisfying the row bound and the integer moment
hypotheses. It proves exponential integrability and the same upper bound for
any $(4e^2 B)^2\le\gamma<1$. The [rank-one kernel test](Checks/Theorem4.lean)
applies this version with a constant envelope and two different centered factors.
