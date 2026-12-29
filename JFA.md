# Mean field limit and propagation of chaos for Vlasov systems with bounded forces

Pierre-Emmanuel Jabin and Zhenfu Wang, *Journal of Functional Analysis*
**271** (2016), no. 12, 3588–3627.
[Published article](https://doi.org/10.1016/j.jfa.2016.09.014) ·
[Preprint and numbering](https://arxiv.org/abs/1511.03769v1) ·
[Lean entry point](JabinWang/JFA.lean)

Import `JabinWang.JFA` to work with the kinetic results. All names below
are relative to `JabinWang.JFA`, unless otherwise indicated. The
[Inventiones results](PAPER.md) use the parent namespace `JabinWang`.

For a given solution, start with the [Euclidean](#main-results-on-euclidean-phase-space)
or [periodic](#main-results-on-the-flat-torus) theorem statements.
For existence and convergence together, start with the
[initial data](#starting-from-initial-data). The
[Section 2 table](#theorem-3-and-section-2) lists all six lemmas and
the two moment propositions. The [probability results](#consequences-of-theorem-2)
specify when the conclusions hold for fixed labels and for the full
sequence of empirical measures.

To inspect the types in Lean after [building the library](#verification),
use the following file.

```lean
import JabinWang.JFA

open JabinWang.JFA

#check theorem1_ae
#check theorem2_ae
#check theorem3_joint_ae
#check TorusCell.theorem2_ae
#check local_chaos_ae
#check independent_chaos_ae
```

## Main results on Euclidean phase space

The [Euclidean entry points](JabinWang/JFA/Euclidean.lean) use the
essential norm of a convolution kernel on a finite-dimensional real
inner product space, with additive Haar measures in position and
velocity. The position volume is atomless.

| Result | Lean declaration | Conclusion |
| --- | --- | --- |
| Proposition 1 | [`proposition1_ae`](JabinWang/JFA/Proposition1.lean) | Global weak solutions for all positive moment orders and all nonnegative diffusion coefficients. |
| Proposition 2 | [`proposition2_ae`](JabinWang/JFA/Proposition2.lean) | Local existence with uniform Sobolev and exponential estimates and propagation of polynomial score growth at zero diffusion. |
| Theorem 1 | `theorem1_ae`, `uniqueness_ae` | Stability of the relative entropy at every time and weak-strong uniqueness. |
| Theorem 2 | `theorem2_ae` | Uniform convergence of the normalized entropy and the [marginal estimates](JabinWang/JFA/UniformChaos.lean) in all three diffusion regimes. |
| Equal diffusivities | `theorem2_finite_ae`, `theorem2_equal_ae` | A quantitative finite-particle bound and the limit, including zero diffusivity, without the extra polynomial score assumption. |
| Theorem 3 | [`theorem3_joint_ae`](JabinWang/JFA/JointTheorem3.lean) | The absolute exponential moment under the product density, starting from the joint weak velocity derivative. |

The comparison theorems take solutions as inputs. The [reference](JabinWang/JFA/VlasovReference.lean)
and the [weak data](JabinWang/JFA/WeakData.lean) use the same
[second-order equation](JabinWang/JFA/KineticPDE.lean) tested against
compact smooth functions. Densities represent probability traces on
the full closed interval. The weak entropy inequality is required only
almost everywhere in time. The strong reference has the endpoint
Sobolev bounds in the paper and the exponential score bound (1.8).
In the vanishing diffusion case the two additional assumptions of
Theorem 2 are stated in [`VanishingData`](JabinWang/JFA/Theorem2.lean).
Fixed labels use exchangeability. Without it the marginal estimate
averages over all ordered choices of different labels.

## Main results on the flat torus

The [periodic entry points](JabinWang/JFA/Torus.lean) are in the
`TorusCell` namespace. Position is periodic and velocity is unbounded.
The [kernel norm](JabinWang/JFA/TorusReduction.lean) is taken on one
open fundamental cell. The boundary faces have Haar measure zero.

| Result | Lean declaration |
| --- | --- |
| Proposition 1, including existence | [`TorusCell.proposition1_ae`](JabinWang/JFA/Proposition1.lean) |
| Proposition 2, including existence | [`TorusCell.proposition2_ae`](JabinWang/JFA/TorusProposition2.lean) |
| Theorem 1, including uniqueness at every time | `TorusCell.theorem1_ae`, `TorusCell.uniqueness_ae` |
| Theorem 2 for all diffusion regimes | `TorusCell.theorem2_ae` |
| Matching diffusion coefficients and finite-particle error | `TorusCell.theorem2_equal_ae`, `TorusCell.theorem2_finite_ae` |
| Theorem 3 with the product density on the cell | `TorusCell.theorem3_ae` |
| Propagation of the phase moment in Proposition 1 | [`TorusCell.LiouvilleData.moment`](JabinWang/JFA/TorusMoment.lean) |

The strong solution satisfies the [second-order equation on its lift](JabinWang/JFA/LiftedEquation.lean).
The weak comparison solutions satisfy the [periodic test equations](JabinWang/JFA/TorusTests.lean).
The proof [derives the interior equation](JabinWang/JFA/LiftedStrong.lean)
and weak continuity before constructing smooth profiles. In the
vanishing diffusion case, the [velocity projection](JabinWang/JFA/MomentView.lean)
makes the discounted moment test periodic. The position contribution
costs a constant depending only on the cell and the moment order.
[Details of the periodic argument](#periodic-position-variables)
appear below.

## Starting from initial data

[Local propagation of chaos](JabinWang/JFA/LocalChaos.lean) combines
the two existence propositions with Theorem 2. Use `local_chaos_ae`
in Euclidean space and `TorusCell.local_chaos_ae` for periodic positions.
The input consists of a bounded kernel, the [one-particle Sobolev
data](JabinWang/JFA/SobolevDatum.lean) and an
[`InitialFamily`](JabinWang/JFA/InitialFamily.lean). The joint initial
laws may be correlated. Their normalized relative entropies must tend
to zero. For each positive particle count the absolute entropy and
one positive power moment must be finite.

The [transfer to the solution traces](JabinWang/JFA/InitialLimit.lean)
handles the choice of the initial representative. At zero limiting
diffusivity, `VanishingStart` allows either eventual zero diffusivity or
the additional polynomial and uniform moment assumptions on the initial
data. The conclusion provides a local reference, global particle
solutions, and the entropy and marginal limits for these solutions
on the same interval. `ParticleLimit.fixed` takes exchangeability at
time zero only.

### Independent initial particles

For matching diffusivities, including zero,
[`independent_chaos_ae` and `TorusCell.independent_chaos_ae`](JabinWang/JFA/IndependentChaos.lean)
start from a single density as in Proposition 2 with one additional
finite positive power moment. The proof obtains
[absolute entropy integrability](JabinWang/JFA/FiniteEntropy.lean)
by comparison with a polynomial probability density, then verifies the
[tensor product conditions](JabinWang/JFA/TensorStart.lean).
With $R$ the comparison rate, the [same particle family](JabinWang/JFA/IndependentLimit.lean)
satisfies, for every positive particle count and every time on the interval,

```math
H_N(t) \le \frac{2(e^{Rt}-1)}{N},\qquad
\|f_{N,j}(t)-f(t)^{\otimes j}\|_1
  \le \sqrt{\frac{4j(e^{Rt}-1)}{N}}.
```

The marginal estimate holds for every ordered choice of distinct labels.
[`IndependentLimit.growing`](JabinWang/JFA/Sublinear.lean) allows
$j=j(N)$ with $j(N)/N\to 0$. At any fixed time,
[`IndependentLimit.empirical_summable`](JabinWang/JFA/EmpiricalSquares.lean)
gives almost sure weak convergence of the empirical laws along counts
$N_n\to\infty$ with $\sum_n 1/N_n<\infty$. The theorem
`IndependentLimit.empirical_squares` takes $N_n=n^2$. Neither statement
requires independence between the systems of different sizes.

### An explicit initial density

The [regression test](Checks/JFA.lean) starts with
[`Examples.model`](JabinWang/JFA/ExponentialData.lean), a normalized
multiple of $e^{-(D+3)\|z\|}$ for the product norm in phase dimension
$D$. Its logarithm is Lipschitz. The
[initial data criterion](JabinWang/JFA/LogLipschitz.lean) and the
finite second moment give the entire deterministic construction for
any essentially bounded convolution kernel.

## The kinetic fluctuation

For a phase point *z* = (*x*, *v*) write *S* for the velocity score
and *μ* for the probability law with density *f*. The position map is
denoted by *π*. The [definitions](JabinWang/JFA/Fluctuation.lean) give

```math
F(x)=\int K(x,\pi w)\,d\mu(w),\qquad
R_N=\frac{1}{N}\sum_{i,j=1}^N S(z_i)\cdot
  \bigl(K(\pi z_i,\pi z_j)-F(\pi z_i)\bigr).
```

For a convolution, take the two-point force to be the kernel at the
difference of its arguments. [`field_eq_spatial`](JabinWang/JFA/Kinetic.lean)
integrates out velocity. With the convention that the kernel vanishes
at zero, `remainder_eq` gives the off-diagonal formula after (1.14).
[`bounded_version` and `remainder_congr`](JabinWang/JFA/Kernel.lean)
explain why the convention matters for an essentially bounded force.

The velocity derivative is specified in distributions by ∇ᵥ*f* = *f S*.
This permits vacuum. A [smooth cutoff](JabinWang/JFA/VelocityCutoff.lean)
proves that an integrable weak derivative of an integrable function has
zero total integral. The spatial cancellation follows either from the
[weak derivative on velocity slices](JabinWang/JFA/WeakScore.lean) or
from the [joint weak derivative](JabinWang/JFA/JointScore.lean) on
Euclidean phase space. In the latter proof, smooth multipliers of
position and the fundamental lemma give zero velocity integral for
almost every position. The base measures need not be finite.

## Theorem 3 and Section 2

| Paper | Lean proof | Result |
| --- | --- | --- |
| Theorem 3 | [`theorem3_joint_ae`](JabinWang/JFA/JointTheorem3.lean), [`theorem3_kinetic`](JabinWang/JFA/Kinetic.lean), [`theorem3_ae`](JabinWang/JFA/Kernel.lean) | The absolute exponential integral with the paper's threshold and numerical bound, including the choice of representative for an essentially bounded force. |
| Section 1.4 | [`exponential_iff_growth`](JabinWang/JFA/ScoreMoments.lean), [`exponential_iff_rate`](JabinWang/JFA/RealRate.lean) | Equivalence of (1.8), linear growth of integer moment roots and finiteness of the supremum over all real orders $p\ge 1$. |
| Lemma 1 | [`lemma1`](JabinWang/JFA/Variance.lean) | The mean of the remainder is zero under the independent law. |
| Lemma 2 | [`variance_identity` and `lemma2`](JabinWang/JFA/Variance.lean) | Orthogonality of distinct ordered pairs, then the bound by four times the squared force bound times the velocity Fisher information. |
| Lemma 3 | [`lemma3`](JabinWang/JFA/Cancellation.lean) | A singleton score label suffices even when it appears in force arguments. A singleton force label outside the left support also suffices. |
| Lemma 4 | [`lemma4`](JabinWang/JFA/Counting.lean) | The full chain of bounds for effective words of even or odd length. |
| Lemma 5 | [`right_count`](JabinWang/JFA/RightCount.lean), [`lemma5`](JabinWang/JFA/Counting.lean) | Exact count by positions of fresh labels. The upper bound omits the factor 2*k* and applies for 2*k* ≤ *N*. |
| Lemma 6 | [`lemma6`](JabinWang/JFA/Counting.lean) | Ordered compositions into positive parts by the [existing equivalence](JabinWang/Compositions.lean). |
| Propositions 3 and 4 | [`proposition3` and `proposition4`](JabinWang/JFA/Orders.lean) | Low-order sum and summable high-order tail, including the constant 5*e*² in the tail. |

For an exponential integral at scale $\lambda$ bounded by $\theta$,
`ExponentialBound.rate_le` bounds the real-order supremum by
$4(1+\log\theta)/\lambda$. The proof rounds each order up to the
next integer and uses monotonicity of the norms on a probability space.
Conversely, for the actual supremum $A$, `exponential_of_rate`
bounds the integral by $1/(1-e\lambda A)$ whenever $0<\lambda$
and $e\lambda A<1$.

The [all-orders proof](JabinWang/JFA/Theorem3.lean) also gives a
shorter route to Theorem 3. Let *M* bound the force and *A* bound the
ratios of the moment roots of the score to their orders. Subtracting
the mean field costs a factor two. The two centering identities then
allow the [joint-support count](JabinWang/Theorem4.lean) with the
envelope 2*M*‖*S*‖. With the paper's parameter the estimate reads

```math
r=8e^2 M A < 1,\qquad
\int e^{|R_N|}\,d\mu^{\otimes N}
\le \frac{2}{1-r^2}
\le 5+6\left(\frac{r}{1-r^2}\right)^2.
```

The moment bound before summation needs no smallness. To recover the
smaller constant in Proposition 4, `high_order` bounds the remainder
by a sum of independent row envelopes. At a tilt giving the geometric
ratio 2/5, the product exponential moment costs at most (5/3) to the
power *N*. For *N* < 3*k* this costs at most exp(2*k*).

## Theorems 1 and 2

The proof separates the two scalar identities supplied by the equations
from the estimates that follow from them. The two inputs in
[`BalanceAt`](JabinWang/JFA/EntropyTrace.lean) are the Boltzmann entropy
inequality for the weak law and a test against the logarithm of the
reference law. `LogPair` records the integrability and support requirements
of this particular test. In the following display *H* is the full KL
divergence for Theorem 1 or the KL divergence **per particle** for
Theorem 2. The letter *D* denotes the total diffusion loss up to time *T*.

```math
L=\frac{32 e^2}{\lambda} M(1+\log\theta_f),\qquad
H(t)\le e^{Lt}H(0),\qquad
H_N(t)+\frac{2}{N}\le e^{Lt}\left(H_N(0)+\frac{D+2}{N}\right).
```

| Step | Lean proof | Scope |
| --- | --- | --- |
| Nonlinear Vlasov interaction | [`vlasov_interaction`](JabinWang/JFA/InteractionEntropy.lean) | Apply the centered interaction estimate to tensor powers and take the sample size to infinity. This works for every finite entropy. |
| Liouville interaction | [`particle_interaction`](JabinWang/JFA/InteractionEntropy.lean) | Change the probability law in the exponential estimate for the remainder. No symmetry is used. |
| Entropy evolution | [`Balance.comparison`](JabinWang/JFA/EntropyTrace.lean), [`trace_gronwall`](JabinWang/JFA/TimeIntegral.lean) | Derive the inequality by subtracting the log test from the entropy inequality. Only almost every intermediate time and the selected endpoint need to be good traces. |
| Proposition 1 | [`proposition1_ae`](JabinWang/JFA/Proposition1.lean) | Global weak solutions for all positive moment orders and all nonnegative diffusion coefficients. |
| Theorem 1 | [`theorem1_balance`, `uniqueness_balance`](JabinWang/JFA/Stability.lean) | Quantitative stability and equality almost everywhere in phase space for equal initial data. |
| Cases I–III | [`diffusion_equal_identity`, `diffusion_positive_identity`, `diffusion_vanishing_identity`](JabinWang/JFA/Diffusion.lean) | Complete the squares for the two scores and sum over labels. |
| Theorem 2 | [`theorem2_finite`](JabinWang/JFA/ParticleBalance.lean), [`theorem2_regimes`](JabinWang/JFA/Regimes.lean) | Finite-particle bound and [uniform convergence](JabinWang/JFA/UniformChaos.lean) on the closed interval for entropy traces. |
| Marginals (1.10) | [`marginal_likelihood`, `marginal_bound`, `rms_bound`](JabinWang/JFA/Marginals.lean) | L¹ bounds on a sigma-finite phase space, allowing zeros of the reference. |

The equal-diffusivity bound has *D* = 0, including the deterministic
case. For a positive limiting diffusivity the mismatch coefficient is
the squared difference of the two diffusivities divided by four times
their product. It multiplies the integrated entropy dissipation.
For vanishing diffusion, the loss is bounded by one quarter of the
particle diffusivity times the integrated sum of squared reference
velocity scores under the actual law. [`DiffusionRegime`](JabinWang/JFA/Regimes.lean)
states the corresponding uniform bounds per particle explicitly.

The marginal estimate for fixed labels uses exchangeability of the
particle law at the time in question. This condition matters because a
single distinguished particle can carry a nonzero entropy cost while
the cost per particle tends to zero. Without symmetry the conclusion
in `Chaos.averaged` concerns the root mean square of the L¹ errors for
ordered samples of distinct labels. Both estimates are uniform in time.

## Bounded tests and vacuum

A second proof removes the assumption that the unbounded log reference
is already an admissible test. For a positive number *η* tending to zero
we use the bounded function log(*f* + *η*) at each site. Its velocity
gradient is *f S* / (*f* + *η*). The raised density need not have finite
mass. It is never treated as a probability law.

| Step | Lean proof |
| --- | --- |
| Derive initial support and cross integrability from finite KL and finite Boltzmann entropy | [`logPair_of_finite`](JabinWang/JFA/Drifts.lean) |
| Combine the weak entropy inequality with the bounded tests | [`cut_at`](JabinWang/JFA/RegularizedTests.lean), [`LossBound.integrated`](JabinWang/JFA/Dissipation.lean) |
| Control the regularized score by exponential convexity and a tail weight | [`raised_exponential`](JabinWang/JFA/Sites.lean), [`raised_score_estimate`](JabinWang/JFA/FloorTilt.lean) |
| Recover support and log integrability by Fatou's lemma | [`Floors.recover`](JabinWang/JFA/LogLimit.lean) |
| Pass to the actual force integral and apply the centered estimate | [`work_converges`](JabinWang/JFA/FloorWork.lean), [`CutComparison.sharp`](JabinWang/JFA/FloorComparison.lean) |
| Obtain the two finite-time estimates and the uniform limit | [`theorem1_logTests`, `theorem2_logTests`](JabinWang/JFA/BoundedComparison.lean), [`chaos_logTests`](JabinWang/JFA/LogChaos.lean) |

The intermediate bound uses a nonnegative function *W* whose negative
exponential is integrable and whose expectation under the weak solution
is bounded in time. Both bounds may depend on *N*. They disappear from
the final estimates. The limiting argument does not require a positive
lower bound for the reference density.

## Compact distributional tests on Euclidean phase space

[`theorem1_weak` and `theorem2_weak`](JabinWang/JFA/WeakComparison.lean)
apply to [`KineticLaw`](JabinWang/JFA/KineticLaw.lean). Its tests are
smooth functions compactly supported in time and in the full
configuration space. The transport flux in velocity is the force
times the density minus the diffusivity times its weak velocity
derivative. For positive diffusivity, the derivative is specified in
distributions. The weak equation does not require bounded velocities.

* [`WeakRule.bounded`](JabinWang/JFA/WeakRule.lean) uses a [radial
  cutoff](JabinWang/JFA/Radial.lean) whose derivative decays at least
  as fast as the reciprocal of one plus the space-time norm.
* [`KineticLaw.paired`](JabinWang/JFA/PairedTesting.lean) uses a
  [common cutoff](JabinWang/JFA/CutoffIntegral.lean) for the scalar
  transport test and the vector test in velocity. The two terms can
  cancel before the cutoff is removed.
* [`SmoothProfile.material_identity`](JabinWang/JFA/SmoothLog.lean)
  gives the exact chain rule with the residual of the kinetic equation.
  [`Approximation.at_site`](JabinWang/JFA/SiteLimit.lean) passes to
  the limit at one site. [`Approximation.tests`](JabinWang/JFA/LiftedLog.lean)
  sums those identities to obtain the bounded log tests.
* [`Approximation`](JabinWang/JFA/Approximation.lean) is a condition on
  the one-particle reference only. It asks for smooth nonnegative
  approximations with bounded values, velocity gradients and equation
  residuals, convergence at the traces and almost everywhere convergence
  of the gradients and residuals. The estimates do not require uniform
  control of individual second derivatives.

## Constructing the smooth reference

[`StrongVlasov.regular`](JabinWang/JFA/StrongVlasov.lean) supplies the
reference in both weak comparison theorems for a continuous version
of the strong solution on Euclidean phase space. The force is bounded
and measurable. The only uniform Sobolev bounds used here are those
on the density and its first derivatives in position and velocity.
The equation is tested in the interior of the time interval.

| Step | Lean proof |
| --- | --- |
| Extend a Sobolev slice by zero in time and commute its spatial derivatives | [`timeZero_partial`](JabinWang/JFA/TimeExtension.lean), [`DistributionalData.extend`](JabinWang/JFA/DistributionalData.lean) |
| Keep the averaging balls inside the open interval, including at the two traces | [`inward_ball`](JabinWang/JFA/InwardTime.lean) |
| Differentiate the convolution using the distributional equation | [`KineticEquation.smooth`](JabinWang/JFA/KineticConvolution.lean) |
| Control the time change by the oscillation on the averaging ball | [`bump_deriv_majorant`](JabinWang/JFA/KineticBump.lean), [`correction_limit`](JabinWang/JFA/TimeCorrection.lean) |
| Prove convergence at Lebesgue points with moving centers | [`smoothAt_lebesgue`](JabinWang/JFA/ShiftedMollifier.lean) |
| Control the transport error uniformly and prove it tends to zero almost everywhere | [`commutator_bound` and `commutator_limit`](JabinWang/JFA/Commutator.lean) |
| Obtain the full approximation used in the logarithmic test | [`KineticData.approximation`](JabinWang/JFA/Regularization.lean), [`StrongVlasov.approximation`](JabinWang/JFA/StrongVlasov.lean) |

The commutator estimate uses the velocity displacement inside the
averaging ball and twice the force bound. For convergence we separately
differentiate the two weak gradients and the full transport term in
the sense of Lebesgue differentiation. This avoids any continuity
assumption on the force.

## Closing the comparison at every time

[`theorem1_sobolev`, `uniqueness_sobolev`, `theorem2_sobolev_finite`
and `theorem2_sobolev`](JabinWang/JFA/SobolevComparison.lean) use a
weakly continuous choice of the reference law. They derive the
continuous density and the smooth approximations. The comparison
solution satisfies its equation with endpoint pairings and only
needs the entropy inequality at almost every time. At this stage
the preliminary tail estimate and the diffusion bounds are explicit
inputs.

1. [`WeakRule.testContinuity`](JabinWang/JFA/WeakContinuity.lean)
   recovers weak continuity from the endpoint formulation of the
   weak equation.
2. [`smoothAt_phase_lipschitz`](JabinWang/JFA/SpatialLipschitz.lean)
   bounds the spatial Lipschitz constants at almost every time.
   [`StrongVlasov.traceLimit`](JabinWang/JFA/TraceLimit.lean) compares
   different scales and extends the comparison to every time.
   [`StrongVlasov.representative`](JabinWang/JFA/Representative.lean)
   preserves the equation and the probability measure of every slice.
3. [`kl_of_tests`](JabinWang/JFA/VacuumDual.lean) detects a possible
   singular part with a test on the zero set of the reference. It
   recovers finite relative entropy by duality on the support.
4. [`kl_closed`](JabinWang/JFA/ClosedKL.lean) proves that compact smooth
   tests suffice and extends continuous upper bounds to exceptional
   times. [`particle_closed`](JabinWang/JFA/ProductTraces.lean)
   applies the argument to the normalized product entropy.

## Tail control and positive diffusion

A single smooth weight for the initial reference suffices for the
preliminary estimates above. [`WeightData`](JabinWang/JFA/InitialWeight.lean)
requires that the negative exponential of the weight be integrable
and that the positive part of the log density plus the weight have
an exponential moment under the reference.

* [`smooth_logWeight`](JabinWang/JFA/SmoothWeight.lean) smooths the
  negative logarithm of an [exponential convolution](JabinWang/JFA/LogWeight.lean).
  Its gradient is bounded independently of the reference.
* [`initial_weight`](JabinWang/JFA/InitialWeight.lean) transfers the
  estimate to the weak initial law by entropy duality, with an explicit
  dependence on the number of particles.
* [`WeakRule.propagate`](JabinWang/JFA/UnboundedTest.lean) justifies
  unbounded positive tests by smooth truncation. Pulling the weight
  back along [free transport](JabinWang/JFA/FreeWeight.lean) cancels the
  velocity in the transport term. [`KineticLaw.moving_bound`](JabinWang/JFA/MovingTail.lean)
  charges at most half the dissipation to the motion of the weight.
* The [weighted entropy bound](JabinWang/JFA/WeightedEntropy.lean)
  and [absorption estimate](JabinWang/JFA/MovingDissipation.lean) give
  [`WeightData.tails` and `WeightData.boundedDissipation`](JabinWang/JFA/TailComparison.lean).
  The second estimate is uniform per particle for convergent diffusivities
  and initially vanishing normalized relative entropy.

## Removing the auxiliary weight hypothesis

The endpoint Sobolev bounds suffice on Euclidean phase space. A weak
derivative tested against translations controls the change in a smooth
pairing. [Approximation of the sign](JabinWang/JFA/Translation.lean)
then gives an L¹ translation bound.
[`StrongVlasov.translation`](JabinWang/JFA/PhaseTranslation.lean)
transfers the bound to the initial trace by weak continuity.

Write *G* for the convolution with a decaying exponential, *d* for the
phase dimension and *q* for the initial reference density. At scale *r*,
the [two bounds](JabinWang/JFA/ScaleError.lean) are

```math
\|q-q_r\|_1\le 2Cr,\qquad q_r\le A r^{-d}G.
```

Where *q* exceeds twice the second bound, the error is at least half
of *q*. Taking *r* = 4⁻ⁿ and summing the increments of
[truncated exponentials](JabinWang/JFA/GeometricTail.lean) proves the
moment estimate for the smoothed negative logarithm of *G*.
[`StrongVlasov.weight`](JabinWang/JFA/SobolevWeight.lean) constructs
the weight without prescribing decay at spatial infinity.

* [`theorem1`, `theorem1_extended`, `weak_strong_uniqueness`](JabinWang/JFA/Theorem1.lean)
  give the comparison at every time, its extended-real version and
  equality of the two densities for identical data. There is no
  restriction to small relative entropy.
* [`theorem2_finite_equal`, `theorem2_equal`, `theorem2_positive`](JabinWang/JFA/ParticleEstimate.lean)
  cover equal diffusivities, including the deterministic system, and
  convergence to a strictly positive diffusivity. Neither case uses a
  uniform polynomial moment of the particle data.

## All three diffusion regimes

[`theorem2`](JabinWang/JFA/Theorem2.lean) combines the cases. Its
`VanishingData` hypothesis is used only at zero limiting diffusivity.
It consists of a polynomial bound of order *k* on the velocity score,
almost everywhere in space and time, and a bound on the initial moment
of order 2*k* per particle. The order may be any positive real number.

The proof derives the uniform estimate under the actual particle law.
For phase radius squared *r* = 1 + ‖*x*‖² + ‖*v*‖², test the weak
equation with

```math
e^{-Ct}\left(\frac{r}{1+\eta r}\right)^k.
```

| Step | Lean proof |
| --- | --- |
| Control both derivatives independently of the cutoff scale | [`capFirst_bound`, `capSecond_bound`](JabinWang/JFA/CappedPower.lean) |
| Compare the smooth power with the paper's moment | [`moment_le_power`, `power_le_moment`](JabinWang/JFA/MomentPower.lean) |
| Compute the velocity Laplacian and cancel the weak score in the paired tests | [`divV_momentVector`](JabinWang/JFA/MomentTest.lean), [`moment_cancellation`](JabinWang/JFA/MomentGenerator.lean) |
| Choose the discount so that the expectation cannot increase, then take the cutoff to infinity | [`KineticLaw.moment_test`, `KineticLaw.phase_power`](JabinWang/JFA/MomentPropagation.lean) |
| Sum over sites for the moment bound in Proposition 1 | [`KineticLaw.moments`](JabinWang/JFA/ParticleMoment.lean) |
| Integrate in time and bound the squared reference score per particle | [`DensityPath.flow_bound`](JabinWang/JFA/FlowBound.lean), [`PolynomialScore.fisher`](JabinWang/JFA/PolynomialScore.lean) |
| Apply the vanishing diffusion square completion and close the limit | [`VanishingData.bounded`, `theorem2_entropy`, `theorem2_marginals`](JabinWang/JFA/Theorem2.lean) |

The moment estimate applies to any weak solution in this class.
[Proposition 1](#global-existence-in-proposition-1) also constructs one.

## Starting from the second-order equations

For a compact smooth test *ψ*, the difference between its two
endpoint pairings is the integral against the solution of

```math
\partial_t\psi+\sum_i
\left(v_i\cdot\nabla_{x_i}\psi+b_i\cdot\nabla_{v_i}\psi
+\varepsilon_N\Delta_{v_i}\psi\right).
```

The score in the entropy dissipation is specified by a weak derivative
on almost every slice when the diffusion coefficient is positive.

| Step | Lean proof |
| --- | --- |
| Expand the Laplacian in velocity directions | [`CanonicalFrame.directions`](JabinWang/JFA/CanonicalFrame.lean), [`CanonicalFrame.kineticOp_eq`](JabinWang/JFA/KineticPDE.lean) |
| Derive flux growth and justify velocity integration by parts | [`FluxScore.growth`](JabinWang/JFA/FluxGrowth.lean), [`FluxScore.rule`](JabinWang/JFA/FluxRule.lean) |
| Convert between the second-order and flux formulations | [`KineticPDE.law`, `KineticLaw.pde`](JabinWang/JFA/FluxEquation.lean) |
| Recover weak continuity from the reference equation | [`ScoreBound.fisher_path`](JabinWang/JFA/ScoreFisher.lean), [`VlasovReference.continuity`](JabinWang/JFA/VlasovReference.lean) |
| Integrate by parts without differentiating the force | [`spatial_multiplier`](JabinWang/JFA/TestDivergence.lean), [`transport_div`](JabinWang/JFA/TransportCancellation.lean) |
| Remove the transport divergence and recover the interior identity | [`interior_identity`](JabinWang/JFA/InteriorFlux.lean), [`VlasovReference.strong`](JabinWang/JFA/ReferenceEquation.lean) |
| Compare for a bounded measurable two-point interaction | [`theorem1_pde`, `theorem2_pde`](JabinWang/JFA/PDEComparison.lean) |
| Transfer to an essentially bounded convolution kernel | [`meanDrift_congr`, `particleDrift_congr`](JabinWang/JFA/KernelTransfer.lean) |

A change on a null set has no effect on the field or on any
off-diagonal interaction under a law with density. The finite-particle
PDE omits the diagonal. In the separate exponential moment problem
the sum includes the diagonal, so the representative there matters.

## Deterministic particle paths

The identity between (1.1) and (1.9) concerns a given set of
trajectories. [`ParticleODE`](JabinWang/JFA/ParticleODE.lean)
requires Lipschitz paths on the finite interval and the Newton
equations almost everywhere in time. With zero self-force,
`empirical_field` identifies the off-diagonal acceleration with
the force generated by the empirical measure. Coincident particles
are counted with their multiplicities.

[`ParticleODE.empirical`](JabinWang/JFA/ParticleODE.lean)
proves (1.3) at zero diffusion in the sense of measures. The
[Lipschitz trace formula](JabinWang/JFA/LipschitzTrace.lean)
gives integrability of the transport test and the identity between
its integral and the two endpoint pairings. The pointwise values of the
kernel matter on individual trajectories. The existence results for
densities below do not require a flow of trajectories.

## Consequences of Theorem 2

[Equation (1.11)](JabinWang/JFA/MarginalEntropy.lean) is proved with
constant one. For exchangeable laws, `marginal_entropy` bounds the
relative entropy per observed particle for any ordered selection of
distinct labels. `Chaos.marginal_entropy_limit` is uniform in time,
the order and the labels. Without exchangeability, `cover_entropy`
proves the bound after averaging over any collection of selections
that covers each label equally often.

[`Density.map_selection`](JabinWang/JFA/Selection.lean)
identifies the marginal density with the law of the selected coordinates
on a possibly infinite phase volume. For exchangeable solutions,
[`Chaos.test_limit`](JabinWang/JFA/MarginalTests.lean) proves convergence
against every bounded measurable test on those coordinates, uniformly
in time and labels. This includes distributional convergence.
[`empirical_mean`](JabinWang/JFA/EmpiricalMean.lean) shows that the
expected empirical measure agrees on every measurable set with the
law of any one label under exchangeability.

The empirical law gives mass 1/*N* to each particle, counting
multiplicities. No symmetry is used in the following results.

| Result | Lean declaration |
| --- | --- |
| Mean square error at most 4($H_N$ + log(√2)/*N*) for every measurable test bounded in absolute value by one | [`empirical_bound`, `Chaos.empirical`](JabinWang/JFA/Empirical.lean) |
| Exponential remainder in the estimate for a deviation event | [`empirical_tail`](JabinWang/JFA/EmpiricalTail.lean) |
| Exceptional probability of order $H_N$ + 1/*N*² outside each weak neighborhood | [`empirical_weak`](JabinWang/JFA/EmpiricalWeak.lean) |
| Weak convergence in probability at each fixed time | [`Chaos.empirical_probability`](JabinWang/JFA/EmpiricalLimit.lean) |
| Almost sure weak convergence along a deterministic subsequence for any common realization | [`Chaos.empirical_subsequence`](JabinWang/JFA/EmpiricalLimit.lean) |
| Almost sure weak convergence along the full sequence for summable uniform normalized entropies | [`Chaos.empirical_ae`](JabinWang/JFA/EmpiricalLimit.lean) |

The mean square limit is uniform over the closed time interval and
over deterministic tests, with both suprema outside the expectation.
The probability-one statements use the weak topology on probability
measures on a separable metrizable phase space. They concern each
fixed observation time. The exceptional null set may depend on time.
They apply to any coupling of the one-time laws.

### Full sequence for a deterministic volume-preserving flow

The following additional result concerns given flows in Euclidean
space. It uses the estimate of Theorem 2 for general initial densities.
For each sufficiently large particle count, suppose the time maps
preserve phase volume, have measurable inverses modulo null sets,
start from the identity and solve (1.1) for almost every initial
configuration. The maps and their inverses are jointly measurable
in time and configuration. See [`VolumeFlow`](JabinWang/JFA/VolumeFlow.lean)
and [`VolumeFlow.solves`](JabinWang/JFA/FlowTrace.lean).

[`VolumeFlow.liouville_ae`](JabinWang/JFA/FlowLiouville.lean)
gives the weak equation and the entropy condition for each transported
density with integrable absolute entropy. The flow preserves null sets
in the required sense, so an essentially bounded kernel suffices.
A general existence theorem for such a flow is outside the scope of
the Liouville existence result.

Suppose the initial particles are independent with the reference law.
For a fixed time $t$, let $A=\exp(Rt)$ where $R$ is the comparison rate.
For every measurable $|\varphi|\le 1$ and $\varepsilon>0$,
[`VolumeFlow.empirical_tail`](JabinWang/JFA/FlowEmpirical.lean)
bounds the probability of an empirical deviation by

```math
\mathbb P\left(\left|\int\varphi\,d\mu_N(t)-
\int\varphi(z) f(t,z)\,dz\right|\ge\varepsilon\right)
\le \exp\left(2+\frac{\sqrt{2}}{A}-\frac{N\varepsilon^2}{4A}\right).
```

The proof conditions the initial product law on the preimage of
the deviation event. If its probability is $a>0$, the
[entropy cost](JabinWang/JFA/ConditionalTensor.lean) is exactly
$-\log a$. Restricting to increasing sets where the log density
is bounded justifies the finite absolute entropy step. The new
terminal law assigns probability one to the event. A
[bounded indicator test](JabinWang/JFA/EventTransfer.lean)
and the [finite-particle estimate](JabinWang/JFA/TransportEvent.lean)
then bound the original probability.

[`VolumeFlow.independent_ae`](JabinWang/JFA/FlowEmpirical.lean)
gives almost sure weak convergence along the entire sequence at each
fixed time. A [change of initial law](JabinWang/JFA/InitialEvent.lean)
and [Borel–Cantelli](JabinWang/JFA/TransportLimit.lean) give
`VolumeFlow.empirical_ae` for correlated initial particles if
$\sum_N H_N(0)<\infty$. Both results allow arbitrary dependence
between systems with different particle counts.

[`VolumeFlow.independent_all_times` and `VolumeFlow.empirical_all_times`](JabinWang/JFA/FlowTimes.lean)
give a single event of probability one for all times in $[0,T]$.
On this event, if $t_N\to t$ in the interval, the empirical laws at
$t_N$ converge weakly to the reference law at $t$. The proof uses
[a bound independent of the number of particles](JabinWang/JFA/ObservableTime.lean)
on the speed of each smooth compactly supported observable. Its
derivative vanishes outside a compact set, even though velocities
can be unbounded. Convergence on a
[countable dense set of times](JabinWang/JFA/MovingTimes.lean)
then extends to moving times, and
[smooth approximation](JabinWang/JFA/SmoothWeak.lean)
gives weak convergence of probability measures.

Starting from the same Sobolev datum as Proposition 2,
[`deterministic_limit_ae`](JabinWang/JFA/FlowStart.lean)
constructs the local reference and proves this conclusion for independent
initial particles and any given family of such flows. No initial
power moment is needed here. For a constant kernel $K=a$, the
[explicit flow](JabinWang/JFA/ConstantFlow.lean) has acceleration
$b_N=(N-1)a/N$ for $N>0$ and maps each $(x,v)$ to
$(x+tv+t^2 b_N/2,v+tb_N)$. Free streaming and translation preserve
volume. The [regression example](Checks/JFA.lean) combines this flow
with the radial density, constructing both sides of the limit.

### What the entropy limit alone implies

Two finite-state probability examples clarify the hypotheses behind
the deductions after Theorem 2. They concern the probability argument
alone. They are independent of the choice of kinetic dynamics.

* [`Examples.specified_label`](JabinWang/JFA/SpecifiedLabel.lean)
  fixes the first coin at heads and samples all remaining coins fairly.
  The normalized entropy tends to zero while the first marginal stays
  at L¹ distance one from the fair law.
* [`Examples.rare_example`](JabinWang/JFA/RareEvents.lean) uses
  exchangeable laws. With probability 1/(*N* + 1) every coin is heads.
  Otherwise the coins are independent and fair. This family satisfies
  `Chaos`. For independent samples across sizes, the second
  Borel–Cantelli lemma gives infinitely many all-heads rows with
  probability one. Thus almost sure convergence of the whole sequence
  requires information beyond the stated entropy limit. Summability
  in `Chaos.empirical_ae` is one sufficient condition.

### Kinetic examples at the initial trace

The two phenomena also occur for solutions of the equations. Both
constructions start with the [explicit initial density](#an-explicit-initial-density)
on nontrivial Euclidean phase space. Write $\nu$ for its law and
$A$ for the [closed unit ball](JabinWang/JFA/BallConditioning.lean),
which has mass strictly between zero and one. The
[change of density](JabinWang/JFA/RowDensity.lean) and
[initial entropy and moment estimates](JabinWang/JFA/WeightedStart.lean)
supply the hypotheses of `local_chaos_ae` for every essentially bounded
kernel and every constant nonnegative diffusion coefficient. Both
examples include a local Vlasov reference, global Liouville solutions
and the uniform limit of the normalized relative entropy.

* [`Examples.kinetic_label`](JabinWang/JFA/KineticLabels.lean) conditions
  only the first particle on $A$. The other particles have independent
  law $\nu$. The first marginal stays at a fixed positive $L^1$ distance
  from the reference at time zero for every particle count.
* [`Examples.kinetic_sampling`](JabinWang/JFA/KineticSampling.lean)
  has exchangeable traces and uniform convergence of each fixed-order
  marginal. At time zero, with probability $1/(N+1)$ all particles
  are sampled independently from $\nu$ conditioned on $A$. Otherwise
  all particles are sampled independently from $\nu$. The construction
  makes the rows for different particle counts independent. Almost
  surely, [infinitely many rows](JabinWang/JFA/RepeatedEvents.lean)
  give the closed ball empirical mass one. The
  [closed-set criterion for weak convergence](JabinWang/JFA/ConcentratedRows.lean)
  then rules out convergence to $\nu$ along the full sequence.

The second example specifies a coupling of the initial laws only.
It makes no assertion about other couplings or individual trajectories.
For independent initial particles within each row, see the
[quantitative bounds and almost sure subsequence result](#independent-initial-particles).

## Periodic position variables

A [fundamental cell](JabinWang/JFA/TorusCell.lean) has coordinates in the
open unit cube, with the corresponding lattice in the covering space.
The velocity remains Euclidean. The single and product
[volume measures](JabinWang/JFA/TorusVolume.lean) are restrictions of
the ambient Haar measures. Test functions agree as germs under the
translations identifying opposite faces. Interior tests and the
restrictions of smooth periodic functions are both admissible.

The [cutoffs](JabinWang/JFA/FoldCutoff.lean) leave the identified
coordinates unchanged near the cell, and exhaust time and velocity.
The weak testing argument applies to a single site and to all particle
coordinates at once. [Continuity of compact test pairings](JabinWang/JFA/FaceContinuity.lean)
also holds for tests that disagree on opposite faces. The proof uses
interior approximation and conservation of the full probability mass.

### Periodic comparison

The [Sobolev assumptions](JabinWang/JFA/TorusSobolev.lean) use one
cell for the L¹ norms and the covering space for weak derivatives.
[Finite tiling](JabinWang/JFA/TorusTiling.lean) transfers all local
mass bounds, even when the velocity range is unbounded. The strong
equation uses the mean field of one cell. Its
[continuous representative](JabinWang/JFA/TorusRepresentative.lean)
and [smooth profiles](JabinWang/JFA/TorusProfile.lean) are periodic
at every time. [Logarithmic tests](JabinWang/JFA/TorusTests.lean)
therefore apply to both weak equations.

To treat the velocity tails, the proof localizes the initial lift in
position, proves a [translation estimate](JabinWang/JFA/TorusTranslation.lean)
for it, and [normalizes the extension](JabinWang/JFA/TorusExtension.lean).
Freezing position in its auxiliary weight costs only a bounded error.
The resulting [velocity weight](JabinWang/JFA/TorusWeight.lean)
preserves both exponential integrability estimates and gives
[uniform dissipation per particle](JabinWang/JFA/TorusTail.lean).

The [comparison theorems](JabinWang/JFA/TorusComparison.lean) in
`JabinWang.JFA.TorusCell` include `theorem1`, `uniqueness`,
`theorem2_finite`, `theorem2_positive` and `theorem2_equal`. Their
weak solutions are specified by the second-order equation, a probability
path, the weak derivative used in the positive diffusion case and the
entropy inequality. At this intermediate step the strong reference uses the distributional
equation on the lift and weak continuity of compact test pairings.
Both follow from the second-order equation at the entry points above.

## Global existence in Proposition 1

The [two entry points](JabinWang/JFA/Proposition1.lean) assume a
probability density, finite initial entropy, the moment (1.6) for
some real order *k* > 0, an essentially bounded convolution kernel
and nonnegative diffusivity. The particle count is positive.
The [solution](JabinWang/JFA/LiouvilleExistence.lean) has the exact
initial trace. The same density and velocity score work on the whole
half-line. At each nonnegative time the mass is one and the entropy
inequality (1.7) holds. The moment is bounded on each finite interval.
Projection to `LiouvilleSolution.data` gives the hypotheses on the
joint law in Theorem 2. The paper omits the proof. The construction
here alternates random velocity increments and deterministic streaming.

For exchangeable initial data, `LiouvilleSolution.symmetry` gives
exchangeability at every nonnegative time. Relabeling particles
[permutes the vertices of the noise cube](JabinWang/JFA/ExchangeStep.lean)
and commutes with free streaming. The symmetry passes to the
[weak limit](JabinWang/JFA/ExchangeLimit.lean) by applying the inverse
permutation to each bounded test. This proves symmetry for the
constructed family without assuming uniqueness of the particle equation.

The [velocity step](JabinWang/JFA/CubeTransport.lean) averages
volume-preserving shifts over the vertices of a cube. The
[covariance and exponential moment](JabinWang/JFA/CubeMean.lean) of
the signs give a [lower bound on the entropy loss](JabinWang/JFA/CubeEntropy.lean)
that treats all velocity coordinates at once. This bound also covers
zero weights. Each step with variance twice the diffusivity times the
step length pays for the [full discrete Fisher term](JabinWang/JFA/CubeAction.lean).

The [iteration](JabinWang/JFA/Walk.lean) retains the densities before
and after each velocity step. Free streaming preserves entropy.
[`Split.Rule.prefix_entropy`](JabinWang/JFA/WalkPath.lean) integrates
the resulting inequality up to any real time, including the fractional
last step.

The [kinetic maps](JabinWang/JFA/KineticShear.lean) preserve the
phase volume by a change of variables on each fiber. This works for
bounded measurable forces, including the nonlinear mean force.
For the torus the construction uses
[translation invariance after reduction](JabinWang/JFA/CellTranslation.lean).
The [two concrete schemes](JabinWang/JFA/KineticScheme.lean) use the
same basis as the second-order formulation.

The [one-step moment bound](JabinWang/JFA/WalkPower.lean) uses the
reflection symmetry of the random velocity increment. It holds for
every real order *k* > 0. The [iteration](JabinWang/JFA/WalkLyapunov.lean)
and [position comparison](JabinWang/JFA/PositionPower.lean) give
[`Split.PositionPower.uniform`](JabinWang/JFA/WalkMoment.lean), a
bound on the moment (1.6) uniform in the time step on bounded intervals.
It applies to both intermediate densities on either position space.

For [compactness at a time slice](JabinWang/JFA/SliceLimit.lean),
the proof changes the reference measure using a strictly positive
[algebraically decaying density](JabinWang/JFA/PolynomialBase.lean).
The moment bound controls the square of its logarithm. The
[correction term](JabinWang/JFA/SliceTail.lean) therefore converges,
which gives lower semicontinuity of the original Boltzmann entropy.
[`Split.liouville_slices`](JabinWang/JFA/LiouvilleSlices.lean) uses a
single reference on all bounded time intervals.

The [interior tests](JabinWang/JFA/SliceTests.lean) determine densities
on either domain. The [moving-time argument](JabinWang/JFA/MovingTraces.lean)
upgrades bounds for smooth pairings to uniform convergence for each
bounded measurable spatial test. Given the discrete jump estimates,
[`Split.compact_path`](JabinWang/JFA/CompactPath.lean) chooses a
jointly measurable probability path on the half-line, including its
initial representative.

The [space-time limit](JabinWang/JFA/CylinderLimit.lean) is identified
on measurable rectangles. A [positive approximation](JabinWang/JFA/PositiveApproximation.lean)
allows the existing compactness argument to handle vacuum, with the
added density going to zero. The [change of measure](JabinWang/JFA/WeightedAction.lean)
preserves the quadratic action on each measurable set. The
[limiting currents](JabinWang/JFA/GlobalCurrent.lean) agree on nested
time cylinders and satisfy an entropy inequality on every prefix.
Identifying the currents with weak derivatives requires the consistency
of the velocity step.

The [Taylor bounds](JabinWang/JFA/UniformTaylor.lean) and the
[exact moments of the displacement](JabinWang/JFA/JumpMoments.lean)
control the signed differences. The error after division by the
noise amplitude tends to zero uniformly in time for positive
diffusivity. [Projection to time slices](JabinWang/JFA/SliceProjection.lean)
and a [countable test argument](JabinWang/JFA/SimultaneousTests.lean)
give a single exceptional set of times. Thus
[`Split.Scheme.flux_score`](JabinWang/JFA/WeakCurrent.lean)
identifies the current as the weak velocity gradient, and
[`Split.score_entropy_path`](JabinWang/JFA/CurrentScore.lean)
gives the entropy inequality with the original Fisher coefficient.

The [quadratic expansion](JabinWang/JFA/JumpGenerator.lean)
recovers the [velocity Laplacian](JabinWang/JFA/VelocityGenerator.lean)
with diffusivity equal to half the variance per unit time.
For [free streaming](JabinWang/JFA/FlightConsistency.lean), velocities
above the support of the test make no contribution. On the torus,
[adjacent cells](JabinWang/JFA/AdjacentCells.lean) give finitely many
candidate shifts, including at corners and simultaneous crossings.
[Compactness](JabinWang/JFA/StreamCharts.lean) turns agreement of
germs into uniform agreement for small steps. The
[four instances](JabinWang/JFA/KineticStreaming.lean) cover the
single and joint equations on each domain.

The [local error](JabinWang/JFA/SchemeRates.lean) is bounded by a
constant times the step length to the power 3/2. Summing the
[secant slopes](JabinWang/JFA/GridError.lean) up to the last grid
node controls every time prefix. The [trace estimates](JabinWang/JFA/SchemeTrace.lean)
supply the time compactness used above.
[`Split.Scheme.equation`](JabinWang/JFA/KineticLimit.lean) passes
the two generator terms to the same limit, with the prescribed
endpoint pairings. The drift is evaluated before the velocity step,
so the Liouville force needs no continuity.

## Compactness for Proposition 2

The initial data in Proposition 2 need no phase moment. A
[truncated weight](JabinWang/JFA/TruncatedWeight.lean) obeys the
same step inequalities as the full Lyapunov function. Sending the
scale to zero under the initial probability law proves
[tightness of both intermediate laws](JabinWang/JFA/VlasovTightness.lean).

Given uniform spatial Lipschitz and supremum bounds, the
[local uniform limit](JabinWang/JFA/CompactProfiles.lean) conserves
mass and converges in $L^1$. The [moving-time proof](JabinWang/JFA/MovingProfiles.lean)
identifies all limits by the same interior tests. It gives a
[jointly continuous path](JabinWang/JFA/ProfilePath.lean) and
uniform convergence in $L^1$ over the closed time interval.
The [mean field](JabinWang/JFA/MeanForceLimit.lean) then converges
uniformly even for a discontinuous interaction.
[`Split.compact_vlasov`](JabinWang/JFA/VlasovCompact.lean)
combines these steps with the second-order equation.

## Gradient estimates for Proposition 2

The [dual phase norm](JabinWang/JFA/PhaseDifferential.lean) is the sum
of the position and velocity gradient lengths. The
[exponential cost](JabinWang/JFA/GradientEnergy.lean) controls the
integral of this norm even in the presence of vacuum. For Lipschitz
densities, [integration along segments](JabinWang/JFA/SegmentIntegral.lean)
and [translation invariance](JabinWang/JFA/ProfileTranslation.lean)
bound the change in total variation. In
[`Split.field_lipschitz`](JabinWang/JFA/FieldRegularity.lean)
the difference falls on the density, so no derivative of the kernel
enters the estimate.

The lifted [inverse maps](JabinWang/JFA/KineticLift.lean) have explicit
Lipschitz constants. The [mixture inequality](JabinWang/JFA/TransportGradient.lean)
compensates for their product by reducing the exponential scale.
The [time interval](JabinWang/JFA/LocalBounds.lean) ends when the
guaranteed scale has fallen by half. It does not depend on the mesh or
the diffusion coefficient. [Induction on the grid](JabinWang/JFA/ProfileSteps.lean)
supplies both uniform profile bounds. When the diffusion is zero,
[`Split.Window.incoming_relative`](JabinWang/JFA/ProfileGrowth.lean)
also propagates the polynomial score bound for every positive order.

The [local derivative limit](JabinWang/JFA/DerivativeLimit.lean)
uses integration by parts and approximation in $L^1$.
[Measurable directions](JabinWang/JFA/DirectionalLimit.lean)
allow testing against a vector attaining the dual norm of the
limiting differential. The [affine lower bounds](JabinWang/JFA/GradientTangent.lean)
and an [exhaustion in radius and slope](JabinWang/JFA/EnergyLimit.lean)
recover the full exponential integral. The
[polynomial envelope](JabinWang/JFA/PolynomialEnvelope.lean)
passes to the same limit. [`Split.Window.solve`](JabinWang/JFA/EnergyPath.lean)
gives these bounds at every time, including the endpoints.

## From Sobolev data to the reference in Proposition 2

The [initial assumptions](JabinWang/JFA/SobolevDatum.lean) specify a
probability density, its two distributional gradients, their essential
bounds and the finite exponential integral. They require no smooth
representative and no moment assumption. Comparison of mollification
scales constructs a Lipschitz representative. The
[gradient identification](JabinWang/JFA/InitialGradient.lean)
preserves the initial score estimates. The score is set to zero on
vacuum, where the differential of the representative vanishes.

The [Euclidean theorem](JabinWang/JFA/Proposition2.lean) supplies a
`VlasovReference` usable directly in Theorems 1 and 2. The
[additional estimates](JabinWang/JFA/ReferenceEstimates.lean)
hold at every time. [Endpoint interpolation](JabinWang/JFA/EndpointInterpolation.lean)
gives one constant for all phase-space norms from $L^1$ to $L^\infty$.
The sum of the two logarithmic gradient lengths is controlled at half
the initial exponential scale by the initial exponential integral.
At zero diffusion an initial polynomial bound of order $k>0$ propagates
with coefficient $F e^{FT}$ for a suitable constant $F$.

The ordinary [Euclidean phase gradient](JabinWang/JFA/PhaseScore.lean)
in the initial hypothesis gives the sum bound with scale divided by
$\sqrt{2}$. Thus an input Euclidean scale $\lambda_0$ gives the
output scale $\lambda_0/(2\sqrt{2})$ with the same upper bound on
the integral. `ReferenceEstimates.phase_exponential` and
`ReferenceEstimates.phase_polynomial` return both estimates in that norm.

The [periodic theorem](JabinWang/JFA/TorusProposition2.lean) starts
from a periodic initial density with distributional gradients on the
cover. Its bounds and probability normalization use a single cell.
A [periodic version](JabinWang/JFA/TorusField.lean) of the force retains
the essential bound. For a compact test on the cover, a
[finite sum of translates](JabinWang/JFA/FinitePeriods.lean) agrees
across opposite faces. Its [kinetic operator](JabinWang/JFA/PeriodicOperator.lean)
is the sum of the translated operators. Unfolding this sum and both
endpoint integrals [recovers the full equation](JabinWang/JFA/LiftFromCell.lean)
on the covering space.

## Verification

On 29 December 2026, the [full project test](README.md#joint-test-of-both-papers)
passed on commit [`2de1e84`](https://github.com/zhenfuwang/jabin-wang-inventiones/commit/2de1e844caa08d3cbc7faf26bfb4694b6d338ced).
All 292 modules in [`JabinWang/JFA/`](JabinWang/JFA) were rebuilt from source.
The [54 individual checks](Checks/Axioms/JFA.lean) cover both domains,
the initial data theorems and the empirical limits. The final audit
checked 20,206 declarations across 2,593 modules in the combined project.

[Full `lake test` log](logs/lake-test-jfa-2de1e84.log) ·
[JFA axiom checks](logs/lake-test-jfa-2de1e84.log#L1875-L1928) ·
[Final axiom audit](logs/lake-test-jfa-2de1e84.log#L5464)

Run `lake build JabinWang.JFA` to build this part of the library, or
`lake test` for the [regression checks](Checks/JFA.lean), the
[printed axiom dependencies](Checks/Axioms/JFA.lean) and the
[project-wide axiom audit](Checks.lean). The audit includes private
declarations. It permits only `propext`, `Classical.choice` and `Quot.sound`.
