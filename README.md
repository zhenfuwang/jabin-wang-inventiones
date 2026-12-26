# Jabin and Wang on quantitative propagation of chaos

This Lean 4 project formalizes results from Pierre-Emmanuel Jabin and Zhenfu Wang,
“Quantitative estimates of propagation of chaos for stochastic systems with
$W^{-1,\infty}$ kernels,” *Inventiones Mathematicae* **214** (2018), 523–591.

[Journal article](https://doi.org/10.1007/s00222-018-0808-y) · [Preprint](https://arxiv.org/abs/1706.09564v3)

The project covers Lemmas 6–11 and the exponential estimates in
[Theorem 3](JabinWang/Theorem3AE.lean) and [Theorem 4](JabinWang/Theorem4.lean).
The statements specify how self-interactions are controlled. The numbering
follows the preprint. The [entropy estimate for Theorem 1](JabinWang/Theorem1Weak.lean)
is proved under explicit analytic hypotheses. The full PDE theorem remains open.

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

## Theorem 1 and Section 2

[Theorem 1 from weak testing](JabinWang/Theorem1Weak.lean) proves the following
conditional estimate for the joint density $\rho_N$ relative to the product
of the one-particle density $r$. The parameter $k$ measures the size of the bounded kernel representatives.

$$
H_N(t)=\frac1N\int \rho_N(t,X)
\log\frac{\rho_N(t,X)}{\prod_i r(t,x_i)}\,dX,
$$

$$
H_N(t)\le e^{M(k+k^2)t}
\left(H_N(0)+\frac1N+M(1+t(1+k^2))|\sigma-\sigma_N|\right).
$$

The main entry point is `theorem1_of_weak_testing`. It takes a weak
Liouville equation on a specified test class, a reference equation and
entropy dissipation at each endpoint. It derives the integrated identities
and time integrability of the interaction used by
[`theorem1_of_field_identities`](JabinWang/Theorem1Fields.lean). The latter
supplies the interaction bound, score budget and Fisher identity to
[`theorem1_of_weak_identities`](JabinWang/Theorem1.lean). All three statements
include $t=0$, $k=0$ and $\sigma_N=\sigma$.

### Weak tests and singular kernels

Write $d\mu=\rho_N\,dt\,dX$ on $(0,s]$ and $v_i=\nabla\log r(t,x_i)$.
The [weak formulation](JabinWang/WeakTesting.lean) keeps the two endpoint
traces separate from the space-time integrals. For the test
$\log\prod_i r(t,x_i)$ the proof proceeds as follows.

1. [Differentiate the log product](JabinWang/LogProduct.lean) in time and
   along one particle coordinate. Integrating the one-particle equation
   gives the reference terms in (28).
2. [Lift one-particle approximations](JabinWang/LiftLogTests.lean) using the
   marginal laws of the particles. This sufficient condition for
   [`LogTestClosure`](JabinWang/LiouvilleTest.lean) permits different
   marginals. The endpoint values and time derivatives converge in weighted
   $L^1$, gradients in $L^2(\mu)$ and Hessians in $L^1(\mu)$.
3. [Pass the singular drift to the limit](JabinWang/LogTestLimit.lean).
   The divergence of the centered matrix acts on $\rho_N\nabla_i\varphi$
   by pairing the bounded matrix with the negative derivative of this
   product. Hölder's inequality controls the product of the particle score
   $u_i$ and the test gradient. [Tracing the log Hessian](JabinWang/WeakLaplacian.lean)
   and using weak differentiation on admissible gradients gives (30),
   including integrability of the Laplacian ratio.
4. [Expand the differentiated product](JabinWang/SingularMatrix.lean).
   With the density in the measure, its entries are

   $$
   (u_{i,\beta}-v_{i,\beta})v_{i,\alpha}
   +\frac{\partial_{\alpha\beta}r(t,x_i)}{r(t,x_i)}.
   $$

   The proof avoids division by $\rho_N$. For (35),
   [`DoubleDivergenceFree.column`](JabinWang/DoubleDivergence.lean)
   transfers the zero double divergence identity to the reference Hessian
   by entrywise $L^1$ approximation.
5. [Test the vector divergences](JabinWang/WeakDivergence.lean) against the
   particle density by taking limits of gradient pairings. Combining the
   [space-time integrals](JabinWang/InteractionTime.lean) yields the
   [signed interaction](JabinWang/IntegratedInteraction.lean) of Lemmas 3
   and 4. One factor $1/N$ comes from the empirical average and one from
   the entropy normalization. For a zero-diagonal kernel, removing the
   diagonal leaves the full convolution in the centered average.

[The weak formulation checks](Checks/Theorem1Weak.lean) instantiate the full
estimate for a stationary product law and check the diagonal convention
at $N=1$. A separate [periodic example](JabinWang/PeriodicJump.lean)
proves that the bounded potential $1/2-x$ on $(0,1]$, extended periodically,
has derivative $\delta_0-1$. Its action on $1+x-x^2$ is $-1/6$.
The limiting argument keeps the trace at the atom.

### Proof in Lean

| Paper | Lean result | Content |
| --- | --- | --- |
| (11) | [`particleEntropy`](JabinWang/Theorem1.lean), [`withDensity_productDensity`](JabinWang/ProductDensity.lean) | Show that the product density induces the product of the one-particle laws. |
| Lemma 1 | [`entropy_inequality`](JabinWang/Entropy.lean), [`entropy_inequality_densities_of_memLp`](JabinWang/EntropyDensities.lean) | Prove the change-of-measure inequality for every positive tilt. An integrable version allows unbounded observables. |
| (28)–(29) | [`weak_entropy_balance`](JabinWang/WeakEntropy.lean) | Subtract the weak logarithmic test identity from entropy dissipation. The external divergence cancels. |
| (30)–(31) | [`diffusion_le`, `score_budget_of_energy_bounds`](JabinWang/Diffusion.lean) | Complete the square for the two score fields and bound the viscosity mismatch using their energies. |
| (33), (39) | [`meanSquare_rowFluctuation_le`](JabinWang/SquareEntropy.lean) | Center each scalar component and use Theorem 3 at every particle. |
| (35)–(37), (40) | [`doubleCentered_rowFluctuation_sub`](JabinWang/CenteredFluctuation.lean), [`abs_pairAverage_le_of_growth`](JabinWang/PairEntropy.lean) | Derive scalar cancellation given the column identity and apply Theorem 4 to both signs. |
| (41)–(42) | [`interaction_le`](JabinWang/InteractionSplit.lean), [`entropy_integral_bound`](JabinWang/EntropyEvolution.lean) | Absorb the Fisher terms and integrate the interaction bound in time. |
| After (42) | [`entropy_gronwall`](JabinWang/IntegralGronwall.lean) | Apply integral Grönwall to $H_N+1/N$ without differentiating the entropy. |

The real-valued integrals assume finite entropy and absolute continuity
of the particle law with respect to the reference law. The zero set of
the reference density is handled explicitly. For a component $V$ bounded
by $B$, subtracting its row mean gives an expected squared empirical mean
averaged over particles of at most $(4eB)^2(H_N+1/N)$. For a doubly centered
kernel with envelope norms bounded by $pD$, the absolute value of its
expected average over ordered pairs is at most $8e^2D(H_N+2/N)$. Both
bounds include the diagonal and allow zero coefficients.

### Deriving the estimates from fields

The [field version](JabinWang/Theorem1Fields.lean) works on a normalized
base space, with an orthonormal family of $d$ coordinate directions.
[InteractionFields](JabinWang/KernelReduction.lean) contains the matrix
potential $V$ of the divergence-free part, the bounded vector part $U$,
and the gradient and Hessian of the reference density as input fields.
Here $k$ bounds each component of $V$ and $U$, including diagonal values.
Choosing $U$ itself as the bounded representative in (38) makes the
second term of that decomposition zero.

- [Bessel's inequality](JabinWang/ReferenceRatios.lean) and the
  [weighted Young estimate](JabinWang/ScoreFluctuation.lean) allocate a
  quarter of the Fisher dissipation to each of the two score terms.
- [Fubini and the change of density](JabinWang/HessianCancellation.lean)
  turn the uncentered identity $\int V(x,y):\nabla^2 r(x)\,dx=0$ for
  every $y$ into the column cancellation in (35). The
  [tensor kernel](JabinWang/TensorKernel.lean) has both cancellations
  and an explicit envelope for Theorem 4.
- [Spatial and space-time Fisher information](JabinWang/FisherTime.lean)
  agree after integration in time. The [coordinate bounds](JabinWang/FieldScores.lean)
  control the reference score and empirical potential. The
  [energy estimate](JabinWang/ScoreBudget.lean) gives (9) from (8)
  and the weak divergence pairing, then bounds the viscosity term in (31).

For $r\ge c>0$, let $G$ bound each gradient entry and $pA$ bound the
$L^p$ norm of the sum of absolute Hessian entries for every positive
integer $p$. Set $g=G/c$ and $a=\max(1,1/c)A$. If $\beta>0$ bounds
particle diffusivity from below, $E_0$ bounds the initial entropy per
particle, and $D$ bounds the external divergence, the proof uses

$$
M=\max\left\{
\frac{2E_0}{\beta}+2d^2g^2+\frac{d^2}{\beta^2}+\frac{2D}{\beta},
\quad
\frac{16e^2}{\beta}(d^3g^2+d)+32e^2a
\right\}.
$$

This constant is independent of $N$ when the input bounds are uniform.
The [field tests](Checks/Theorem1Fields.lean) check the column cancellation
and instantiate the theorem for a stationary product law with a nonzero
constant matrix potential. [Other tests](Checks/Theorem1.lean) cover a
point mass against a uniform binary product law and a zero envelope.

### Analytic inputs still open

- [`WeakLiouvilleStep`](JabinWang/WeakLiouville.lean) assumes weak testing
  with the singular drift represented by distributional duality, weak
  differentiation on admissible gradients and the entropy inequality (8).
  Passing from distributional solutions in Definition 2 to these endpoint
  statements, including the almost-everywhere time qualification in (8),
  remains open.
- The admissible test class and its derivatives must be realized on the
  torus. The proof needs approximations in the weighted norms above and
  convergence of the empirical and mean divergence actions on density
  approximations. It also needs the regularity and integrability conditions
  stated in the theorem.
- The kernel decomposition, the score fields and the reference derivatives
  must be identified for the actual PDE. This includes verifying the
  diagonal convention, constructing bounded representatives controlled by
  the negative Sobolev norms, and supplying the double divergence condition
  and Hessian approximation used for the column identity.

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
