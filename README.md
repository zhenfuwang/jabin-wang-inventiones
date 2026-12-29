# Jabin and Wang on quantitative propagation of chaos

[![Stable release v1.0.0](https://img.shields.io/badge/release-v1.0.0-blue)](https://github.com/zhenfuwang/jabin-wang-inventiones/releases/tag/v1.0.0 "View the v1.0.0 release")
[![lake test passed for v1.0.0](https://img.shields.io/badge/lake%20test-passed-brightgreen)](logs/lake-test-bdf24c1.log "View the full lake test log for v1.0.0")

This Lean 4 project formalizes results from Pierre-Emmanuel Jabin and Zhenfu Wang,
“Quantitative estimates of propagation of chaos for stochastic systems with
*W*<sup>−1, ∞</sup> kernels,” *Inventiones Mathematicae* **214** (2018), 523–591.

[Journal article](https://doi.org/10.1007/s00222-018-0808-y) · [Preprint](https://arxiv.org/abs/1706.09564v3)

Start with the [guide to the numbered results](PAPER.md) for the four
theorems, the corollary, the five propositions, the eleven lemmas and
the three definitions. It links to the proofs and identifies the
qualifications needed for the statements in the preprint.

The [main entropy estimate](JabinWang/Theorem1Original.lean) includes
the shift 1/*N*, the viscosity error and the two infimum norms from
Definition 1. The [proof following Section 2.6](JabinWang/Theorem1SplitKL.lean)
uses the Hessian moment rate displayed in the paper. A
[first-order argument](JabinWang/Theorem1SplitW1.lean) also handles
references for which that rate is infinite. Both arguments use a
positive diffusion floor and control the external field through its
distributional divergence. The [weak
formulations](#scope-of-the-weak-formulations) specify the meaning of
the singular interactions and the time traces. See also the
[uniform estimate](#uniformity-in-the-particle-count) and the
[strong propagation of chaos result](#corollary-1-and-finite-marginals),
including [transport on the torus](#wasserstein-distance-in-remark-5).
The [Theorem 2 section](#theorem-2-and-vanishing-viscosity) covers the
weak Sobolev formulation for both classes of kernels, the weighted
log Hessian bound, [closed-interval estimates](#theorem-2-at-every-time)
and the dependence on the time horizon.

The same library also covers [Jabin and Wang, *Journal of Functional
Analysis* **271** (2016), 3588–3627](JFA.md), on the mean field limit
and propagation of chaos for Vlasov systems with bounded forces.
Import [`JabinWang.JFA`](JabinWang/JFA.lean) for the kinetic results.
The comparison and chaos theorems on [Euclidean phase space](JabinWang/JFA/Euclidean.lean)
and on a [flat position torus](JabinWang/JFA/Torus.lean) use the second-order
distributional equations and an essentially bounded convolution kernel.
[Proposition 1](JabinWang/JFA/Proposition1.lean) constructs global
Liouville solutions, preserving exchangeability of the initial data.
Proposition 2 constructs local Vlasov solutions in [Euclidean space](JabinWang/JFA/Proposition2.lean)
and on the [torus](JabinWang/JFA/TorusProposition2.lean). The
[initial data theorems](JFA.md#starting-from-initial-data) combine
these constructions with Theorem 2, including an explicit rate for
independent particles. The [proof map](JFA.md) covers the kinetic
exponential moment, the three diffusion regimes and the precise
hypotheses for marginal and empirical convergence. Two
[examples with kinetic solutions](JFA.md#kinetic-examples-at-the-initial-trace)
show why the choice of labels and the coupling across particle counts matter.
For [given deterministic volume-preserving flows](JFA.md#full-sequence-for-a-deterministic-volume-preserving-flow),
independent initial particles give almost sure empirical convergence
along the full sequence [simultaneously at all observation times](JabinWang/JFA/FlowTimes.lean).
See the [joint test results](#joint-test-of-both-papers) for both papers.
The release and test badges above refer to the original Inventiones release.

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
The [test target](Checks.lean) imports the [examples](Examples.lean) together
with the library, checks boundary cases and prints the [dependencies of
the main results](Checks/Axioms). It audits the transitive axioms of all
declarations in these modules, including private lemmas. Any dependency
outside `propext`, `Classical.choice` and `Quot.sound` fails the test.

### Full test results

#### Joint test of both papers

On 29 December 2026, **`lake test` passed** on commit
[`2de1e84`](https://github.com/zhenfuwang/jabin-wang-inventiones/commit/2de1e844caa08d3cbc7faf26bfb4694b6d338ced).
The test ran in a fresh archive of the commit with Lean 4.24.0 and
`LEAN_NUM_THREADS=4`. It reused the pinned dependency packages and
rebuilt every project module from source, including all 292 modules in
[`JabinWang/JFA/`](JabinWang/JFA).

[Full `lake test` log](logs/lake-test-jfa-2de1e84.log) ·
[JFA axiom checks](logs/lake-test-jfa-2de1e84.log#L1875-L1928) ·
[Final axiom audit](logs/lake-test-jfa-2de1e84.log#L5464)

| Measure | Result |
| --- | --- |
| Time interval (UTC) | 21:28:10–23:51:52 |
| Elapsed time | 2 h 23 min 42 s |
| Exit code | `0` |
| Diagnostics | 0 errors, 0 warnings |
| Axiom audit | 20,206 declarations across 2,593 modules |
| Axioms used | `propext`, `Classical.choice`, `Quot.sound` |
| Declarations depending on `sorryAx` | 0 |

#### Inventiones 2018 release v1.0.0

On 28 December 2026, **`lake test` passed** on commit
[`bdf24c1`](https://github.com/zhenfuwang/jabin-wang-inventiones/commit/bdf24c1618c7726b3b6ea74889520cf10d3485d4).
The run used Lean 4.24.0 with `LEAN_NUM_THREADS=4` and reused valid Lake
cache entries. It covered the library, the checks and all nine examples.

[Full `lake test` log](logs/lake-test-bdf24c1.log) · [Final axiom audit](logs/lake-test-bdf24c1.log#L4218)

| Measure | Result |
| --- | --- |
| Time interval (UTC) | 14:37:28–16:10:16 |
| Elapsed time | 1 h 32 min 48 s |
| Exit code | `0` |
| Diagnostics | 0 errors, 0 warnings |
| Axiom audit | 16,852 declarations across 2,298 modules |
| Axioms used | `propext`, `Classical.choice`, `Quot.sound` |
| Declarations depending on `sorryAx` | 0 |

## Proposition 1 and the particle energy estimate

[**`proposition1`**](JabinWang/Proposition1.lean) gives a single density
and weak gradient for (6), (8), (9) and (10) when *N*, *T* > 0 and
$\sigma_N\ge\sigma>0$. The [chosen law](JabinWang/Proposition1Closed.lean)
agrees with the prescribed initial density up to null sets. Its pairing
with every bounded measurable observable is continuous. The weak equation
on each prefix and the entropy inequalities hold at every time, including
*T*. The product in (10) is defined for each pair. Its estimate holds
on average for arbitrary data and for each pair for exchangeable data.

[**`proposition1_of_absolute`**](JabinWang/MultiplierExistence.lean)
extends this construction to unbounded external fields. Keep the bound
on $`\mathrm{div}\,F`$ and suppose that
```math
|F|-\int |F|=\mathrm{div}\,V,\qquad V\in L^\infty.
```
One can equivalently use the [componentwise test condition](#external-fields-that-act-on-densities-with-integrable-derivatives)
in [`proposition1_of_multiplier`](JabinWang/Proposition1.lean).
The current of every label is integrable up to *T*, even if its moment
under the initial law is infinite. A [counterexample](#why-bounded-divergence-alone-does-not-give-existence)
shows that bounded divergence alone cannot ensure existence for every
finite-entropy initial law. For any given solution of Definition 2
with these hypotheses and finite initial entropy,
[`selection_of_absolute`](JabinWang/Proposition1Closed.lean) supplies
a representative with the terminal weak equation and the same gradient.

[**`theorem1_from_initial_of_memLp`**](JabinWang/Theorem1FromForms.lean)
constructs a solution for arbitrary allowed interaction kernels when
*d* ≥ 2, *F* ∈ *L*<sup>*r*</sup>, *r* > 1 and 2*r* ≥ *d*, with the same bounded
divergence hypothesis. This includes [the strong critical exponent](JabinWang/Theorem1FromForms.lean)
*r* = *d*/2 for *d* > 2. The result gives Proposition 1, the current up to
*T* and the estimates of Theorem 1 against every regular reference
for one choice of particle law. The [approximation argument](#existence-by-approximation-of-the-external-field)
also treats fields specified by a quadratic estimate.

[**`theorem1_from_initial_weak_critical`**](JabinWang/Theorem1FormBound.lean)
reaches weak *L*<sup>*d*/2</sup> for *d* > 2. More generally, a
[finite quadratic bound on the speed](#existence-at-the-weak-critical-exponent)
gives one solution satisfying the shifted estimates, the full current
condition and the comparison estimates. This applies to
[whole families of initial laws](JabinWang/CriticalLaws.lean).

For parallel shear flows, a
[necessary and sufficient condition on the initial marginals](#existence-with-arbitrary-longitudinal-dependence)
covers external fields beyond the multiplier class, even with a
compressible interaction and correlated initial data.

[**`proposition1_exchangeable`**](JabinWang/Proposition1Symmetry.lean)
constructs a symmetric solution for symmetric initial data. The
[separation argument](JabinWang/ExistenceSymmetric.lean) averages the
test over permutations before constructing the exponential trial density.
It does not require uniqueness. The [singular interaction test](Checks/ParticleExistence.lean)
uses an [exchangeable density](Checks/Parity.lean) taking the values
zero and two on sets of equal volume. Its entropy is $\log 2$ for every
positive particle count.

[**`proposition1_exists`**](JabinWang/Proposition1Existence.lean)
constructs a Definition 2 entropy solution from any measurable probability
density *p* on the product torus with finite entropy. Its time-zero value
is exactly *p*. The theorem assumes *σ*<sub>*N*</sub> > 0, $`F,\mathrm{div}\,F\in L^\infty`$
and $`K,\mathrm{div}\,K\in\dot W^{-1,\infty}`$. No smooth-kernel
approximation of the solution is required. The preprint states a
strictly negative initial entropy in Proposition 1. Such a density
cannot exist on a unit-volume torus. The finite-entropy formulation
gives a nonvacuous statement.

[**`proposition1_nine`**](JabinWang/Proposition1Nine.lean) starts from a
given entropy solution in Definition 2 with finite initial entropy,
$\sigma_N\ge\sigma>0$, bounded distributional divergence of *F*, and
the two negative Sobolev conditions. It proves (9) almost everywhere
for the input laws and at every time for a [representative selected
from the particle equation alone](JabinWang/ParticleSelection.lean).
This representative also satisfies (8) everywhere. Write
$S(p)=\int p\log p$ and let *I*<sub>*N*</sub>(*s*) denote the integral of the sum
of the Fisher informations over [0, *s*]. For the selected law *q*,

```math
S(q(s))+\frac{\sigma_N}{2}I_N(s)\le S(\rho_N(0))+
\frac{Ns}{2\sigma}\|\mathrm{div}\,K\|_{\dot W^{-1,\infty}}^2+
Ns\|\mathrm{div}\,F\|_{L^\infty}.
```

The [extended formulation](JabinWang/Proposition1Energy.lean) also
applies to the representatives of Theorem 1. The [divergence bound](JabinWang/DivergenceBudget.lean)
uses the Euclidean length of the vector potential in Definition 1.
[Equivalence of norm conventions](JabinWang/FrobeniusSize.lean)
compares the Frobenius norm of a potential with the entrywise bound
used for Theorem 1. The proof takes an infimum over all admissible
potentials. No minimizing potential is assumed.

For [incompressible drifts](JabinWang/UniformRigidity.lean), any entropy
solution with uniform initial law stays uniform almost everywhere and
has zero cumulative Fisher information throughout the closed interval
on the selected version. [The line kernel](Checks/IncompressibleEnergy.lean)
has Frobenius negative norm 1/2 and zero divergence contribution in (9).

### A total entropy estimate using the divergence of the interaction

For the uniform comparison set $D_N(s)=\int\rho_N(s)\log\rho_N(s)$,
and let *I*<sub>*N*</sub>(*s*) be the total Fisher integral from 0 to *s*. Write
$`L=\|\mathrm{div}\,K\|_{\dot W^{-1,\infty}}`$ using the entrywise
potential norm and $A=8d L^2/\sigma_N$. For every $s\in[0,T]$,
[**`DivergenceEstimate.bound`**](JabinWang/DivergenceInterval.lean) gives
```math
D_N(s)+\frac{\sigma_N}{2}I_N(s)+\frac12
\le e^{As}\left(D_N(0)+\frac12+Ns\|\mathrm{div}\,F\|_\infty\right).
```
This estimate complements (9). For $`\mathrm{div}\,F=0`$ the
right side has no explicit factor of *N*, even for a compressible
interaction. The solenoidal component of *K* does not enter *A*.

* [A bounded vector field](JabinWang/DivergenceRepresentative.lean)
  represents the same divergence with every component bounded by 2*L*.
  Its mean and diagonal value are zero.
* [Theorem 3 and the entropy inequality](JabinWang/DivergenceFluctuation.lean)
  bound a single empirical row. Summing the [squared Euclidean norms](JabinWang/DivergenceEnergy.lean)
  of these rows costs at most $16dL^2(D_N+1/2)$.
* [Integration by parts](JabinWang/DivergenceIntegrated.lean) and Young's
  inequality use half the diffusion. A [continuous upper bound](JabinWang/DivergenceCeiling.lean)
  permits Grönwall's inequality without differentiating the entropy.

Starting from [Definition 2](JabinWang/DivergenceDefinition.lean), take
$D_N(0)\to0$, $L_N^2/\sigma_N\to0$ and
$`N\|\mathrm{div}\,F_N\|_\infty\to0`$. Then the full joint entropy,
the viscosity-weighted Fisher integral and the joint and marginal
*L*<sup>1</sup> errors vanish. The selected laws give genuine time suprema. For
the [original input densities](JabinWang/DivergenceEssential.lean),
the [essential suprema coincide](JabinWang/JointEntropyTraces.lean)
whenever the initial entropy is finite. This includes all sufficiently
large particle counts. A [compressible shear example](Checks/ShearLogarithmic.lean)
uses $\sigma_N=\log(N+1)$.

### A variational construction for Proposition 1

[**`Existence.Balance.exists_solution`**](JabinWang/ExistenceRecovery.lean)
reduces existence to one feasible trial for each combined test, a closed
linear side condition and the algebraic properties of the weak equation.
This reduction works on any finite spatial measure space. The unknowns
are a density *p* and signed derivative coordinates *w*<sub>*j*</sub>. Write
$H(p)=p\log p-p+1$ and

```math
G(p,w)=pf-\sum_j w_j U_j + \sigma_N\sum_j w_j^2/p.
```

Here *f* is the total external divergence and *U* is a bounded potential
for the interaction divergence. For a nonnegative continuous time test
*a* and *b* > 0 put $`A(s)=b+\int_s^T a(t)\,dt`$. Each constraint adds
$\int(aH+AG)-A(0)S_0$ to the weak balance for a smooth test.
The proof proceeds as follows.

1. [Finite-dimensional separation](JabinWang/ExistenceSeparation.lean)
   combines the single-test witnesses into approximate solutions for
   finite families of tests. These approximations need no mass constraint.
2. [Two choices of test](JabinWang/ExistenceBalance.lean) bound the
   mass, entropy and Fisher information. [Weak compactness](JabinWang/ExistenceVacuum.lean)
   preserves the vacuum condition. [Lower semicontinuity](JabinWang/ExistenceLimit.lean)
   follows from bounded affine minorants of both nonlinear terms.
3. [Removing the positive shift](JabinWang/ExistenceFeasible.lean)
   recovers the equation. [Integration over the time triangle](JabinWang/ExistenceTriangle.lean)
   and [continuous localization](JabinWang/ExistenceSign.lean) then give
   $\int H(p(t))+\int_0^t\int G(p,w)\le S_0$ for almost every *t*.

For the particle system, the [single-test construction](JabinWang/ExistenceSingle.lean)
takes $p=\exp(\varphi/A)$, $w=\nabla p$, where the smooth test *φ*
vanishes at *T*. The [time contribution](JabinWang/ExistenceTimeIdentity.lean)
is $\partial_s(A(p-1))$. The initial face is bounded using the tangent
inequality for *H*. The [spatial chain rule](JabinWang/ExistenceProfile.lean)
reduces the second-order term to the Hessian of *p* paired with a
[translated matrix of zero double divergence](JabinWang/ExistenceMatrix.lean).
The weak time equation [recovers unit mass](JabinWang/ExistenceMass.lean).
The [distributional actions](JabinWang/ExistenceRelative.lean)
identify the [weak equation](JabinWang/ExistenceEquation.lean) and
[extended dissipation](JabinWang/ExistenceEnergy.lean) in Definition 2.

For an unbounded external field the generator uses a [first-order
form of the external term](JabinWang/ExistenceFlux.lean) with bounded
coefficients. The [trial identity](JabinWang/ExistenceExternal.lean)
recovers the divergence of *F* in the spatial cancellation. In the
[limiting equation](JabinWang/ExistenceSplitFlux.lean), the weak
gradient and finite Fisher cost recover the actual integrable product
with *F*(*x*<sub>*i*</sub>). The argument works for the symmetric construction too.

[**`Existence.System.cluster`**](JabinWang/ExistenceSystemLimit.lean)
also treats families of equations with common initial data and entropy
production. It selects exact evolutions with a weak limit satisfying
the common entropy, mass and gradient conditions, including symmetry
for exchangeable initial laws. The proof [combines the trial
ultrafilters](JabinWang/ExistenceCluster.lean) before taking limits.
This retains the bounds from the mass tests even for a limit with
vacuum. The equation itself still requires passage to the limit in
the varying coefficients.

For this step, let *M*<sub>*n*</sub> denote the space-time laws and suppose that
their pushforwards by a measurable map *r* are a fixed measure *ν*.
[The limit law](JabinWang/ExistencePopulationLimit.lean) *M* has the
same pushforward. For an essentially bounded test *b* and
*g*<sub>*n*</sub> → *g* in *L*<sup>1</sup>(*ν*),
[**`PopulationLimit.projected_varying`**](JabinWang/ExistenceProjectedLimit.lean)
proves along the selected ultrafilter that
```math
\int g_n(r(z)) b(z)\,dM_n(z)
\longrightarrow \int g(r(z)) b(z)\,dM(z).
```
The proof truncates *g* and controls the error uniformly by its
*L*<sup>1</sup> [tail](JabinWang/ExistenceFieldCut.lean) under *ν*.

### Existence by approximation of the external field

[**`theorem1_from_initial_of_form`**](JabinWang/Theorem1FromForms.lean)
uses the following test on $k=|F|$. For every *ε* > 0 there
is a bounded measurable periodic *g* such that
```math
\int |k-g|\,\varphi^2
\ \le\ \varepsilon\int (\varphi^2+|\nabla\varphi|^2)
```
for all smooth periodic *φ*. One may check this for [each
coordinate](JabinWang/FieldFormNorm.lean) or use [truncations](JabinWang/FormTails.lean)
of *k* itself. Strong *L*<sup>*r*</sup> integrability in the range above implies
this condition by [dominated convergence](JabinWang/FormTruncation.lean)
and the quadratic estimate.

1. A [bounded vector field](JabinWang/FieldCorrection.lean) *V* with
   $`\mathrm{div}\,V=f`$ exists because $`f=\mathrm{div}\,F`$ has
   zero mean. Set $`F_n=V+(F-V)*\eta_n`$. The [solenoidal part](JabinWang/FieldPreserving.lean)
   remains solenoidal, so $`\mathrm{div}\,F_n=f`$ for every *n*.
   [Translation invariance](JabinWang/FormAveraging.lean) preserves the
   quadratic constant under smoothing. [Approximation by bounded
   potentials](JabinWang/FormSmoothing.lean) gives convergence in the
   displayed estimate.
2. Take the exact evolutions with fields *F*<sub>*n*</sub> and common interaction
   potentials. The [single-label bound](JabinWang/ExistenceFormControl.lean)
   for $|F_n-F|$ holds under **every** approximating space-time law *M*<sub>*j*</sub>.
   Its constant depends on the initial entropy, diffusion, time, particle
   count, interaction divergence and *f*. Therefore
   $`\sup_j\int |F_n(x_i)-F(x_i)|\,dM_j\to0`$.
3. [Truncation and Fatou's lemma](JabinWang/ExistenceAbsoluteLimit.lean)
   pass the same bound to the limit law. [Fixing an intermediate index](JabinWang/ExistenceVaryingLimit.lean)
   then gives convergence of the diagonal integral. The [residual of the
   zeroth system](JabinWang/ExistenceFormSystems.lean) handles the fixed
   terms. The [drift difference](JabinWang/ExistenceDriftLimit.lean)
   gives the [compact equation](JabinWang/ExistenceFormEquation.lean).
   The [closed solution](JabinWang/Proposition1Approximation.lean)
   retains symmetry for exchangeable initial data.

The [four-dimensional check](Checks/FormExistence.lean) uses a shear
of order 4/3 in three transverse variables and adds
$\sin(2\pi x_2)e_2$. Its divergence is nonzero and bounded. The field
belongs to *L*<sup>2</sup> and fails the first-order multiplier condition.
The interaction has a transverse component and nonzero divergence.
The construction works for every finite-entropy initial law.

### Exact criteria for the two approximation procedures

For a measurable periodic *k*, [approximation by bounded potentials](JabinWang/FormUniformSmall.lean)
in the preceding test norm is equivalent to the following condition.
For every *ε* > 0 there is a finite *B*<sub>*ε*</sub> ≥ 0 with
```math
\int |k|\varphi^2
\le \varepsilon\int(\varphi^2+|\nabla\varphi|^2)
   +B_\varepsilon\int\varphi^2.
```
The [forward implication](JabinWang/InfinitesimalForm.lean) splits off a
bounded approximation. In the converse direction a
[smooth cutoff of the test](JabinWang/EnergyHighTest.lean) has small
*L*<sup>2</sup> [mass at high levels](JabinWang/EnergyHighBound.lean) relative to the
original energy. This gives a [uniform estimate](JabinWang/FormHighSplit.lean)
for the high levels. The low levels only require the integral of the
error. In dimension one the [line estimate](JabinWang/FormLine.lean) works
for every integrable potential.

For *d* > 1 and bounded distributional divergence, the
[field criteria](JabinWang/FieldFormCriteria.lean) give exact equivalences.

| Approximation by bounded fields with the same divergence | Condition on $\lvert F\rvert$ |
| --- | --- |
| Errors tend to zero in form norm | Infinitesimal form bound as above |
| Errors tend to zero in *L*<sup>1</sup> and have a uniform form bound | Finite form bound |

For a profile comparable up to bounded terms to a power of order *a*
in *m* transverse coordinates, the [first condition](JabinWang/ShearApproximablePower.lean)
holds exactly for *a* < *m* and *a* < 2. The second holds exactly for *a* < *m*
and *a* ≤ 2. At *a* = 2 < *m* a [weighted gradient estimate](JabinWang/ShearBarrierWeighted.lean)
and absorption would force [integrability](JabinWang/ShearHardyEndpoint.lean) of the power of order *m*
if an infinitesimal bound held. Adjoining a coordinate
[preserves the test constants](JabinWang/ShearFormProjection.lean).
The thresholds survive [additive perturbations](JabinWang/ShearFormPerturbation.lean)
with infinitesimal form bounds. The [strict separation test](Checks/FormSeparation.lean)
uses the compressible inverse square example from the weak critical construction.

### Shifted entropy and uniform integrability of the current

[**`Existence.System.moment_solution`**](JabinWang/MomentSolution.lean)
strengthens the variational construction. Put
```math
E_R(s)=(R+s)\log(1+s/R)-s,\qquad S_R(p)=\int E_R(p),\quad R\ge1.
```
For a fixed system, particle count and time horizon there is a
*δ* > 0 such that for **each** initial probability density *p* of
finite entropy one can choose a solution with the following property.
If *k* is measurable and $`\int |k|\varphi^2\le C\|\varphi\|_{H^1}^2`$ for
smooth periodic tests, *C* > 0, then
```math
\int_0^T\!\!\int |k(x_i)|\rho_N(t,X)\,dX\,dt
\le RT\|k\|_1 + \frac{C}{\delta} S_R(p).
```
The [same solution](JabinWang/MomentTransfer.lean) works for every
$i,k,C,R$. The [choice of coefficient](JabinWang/ShiftedRate.lean)
only involves the diffusion, horizon and bounds on the external
divergence and interaction potential in the entropy production.
It therefore works across a [family of equations](JabinWang/MomentCluster.lean)
with common production.

The proof inserts [additional linear constraints](JabinWang/MomentConstraint.lean)
in the separation argument. A finite combination with nonnegative
weights *c*<sub>*j*</sub> and shifts *R*<sub>*j*</sub> leads to the implicit trial
```math
\varphi=A(t)\log u+B(t)\sum_j c_j\log(1+u/R_j).
```
Here *A* is the original tail weight and *B* is a decreasing exponential.
[Inversion in logarithmic coordinates](JabinWang/ShiftedInverse.lean)
gives a positive smooth spatial profile. The
[time integral](JabinWang/ShiftedTangent.lean) uses the convex conjugate
of $AH+B\sum_j c_j E_{R_j}$. In the [spatial calculation](JabinWang/ShiftedSpatial.lean),
$u\nabla\varphi$ is the gradient of
$Au+B\sum_j c_j(u-R_j\log(1+u/R_j))$.
This preserves the [matrix cancellation](JabinWang/ShiftedFlux.lean)
for the distributional kernel. A common [coercive estimate](JabinWang/ShiftedCoercivity.lean)
leaves a positive multiple of $(u^2+|\nabla u|^2)/(R_j+u)$ for each
shift. [Testing](JabinWang/ShiftedPairing.lean) with $u/\sqrt{R_j+u}$
gives the desired moments. [Separation](JabinWang/MomentProblem.lean)
handles all bounded observables simultaneously, and
[truncation](JabinWang/MomentPotential.lean) removes the bound.

By the [initial estimate](JabinWang/ShiftedInitial.lean), $S_R(p)\to0$. Thus errors converging
to zero in *L*<sup>1</sup> with uniformly bounded quadratic forms vanish
[uniformly under the selected laws](JabinWang/MomentUniform.lean).
This suffices to [pass to a varying current](JabinWang/MomentCurrent.lean).
The [inverse square check](Checks/ShiftedMoments.lean) treats a
singularity in three transverse directions.

### Existence at the weak critical exponent

[**`theorem1_from_initial_of_form_bound`**](JabinWang/Theorem1FormBound.lean)
takes an initial probability density of finite entropy, positive
diffusion $\sigma_N\ge\sigma>0$, both negative Sobolev bounds on the
kernel and $`\mathrm{div}\,F\in L^\infty`$. Its hypothesis on the
speed is a single finite bound
```math
\int |F|\varphi^2 \le C\int (\varphi^2+|\nabla\varphi|^2)
```
on smooth periodic tests. There is no smallness assumption on *C*.
For *d* > 2 the [weak critical case](JabinWang/Theorem1FormBound.lean)
allows $`|\{|F|\ge t\}|\le (B/t)^{d/2}`$ for all *t* > 0.
The same construction applies in two dimensions with any weak
exponent strictly above one.

The [bounded approximations](JabinWang/UniformFormApproximation.lean)
preserve the divergence exactly. The component errors have uniformly
bounded quadratic forms and converge to zero in *L*<sup>1</sup>.
The [shifted entropy estimates](#shifted-entropy-and-uniform-integrability-of-the-current)
control these errors under all the approximating laws. Splitting the
[residual](JabinWang/ExistenceCriticalEquation.lean) at one fixed
bounded approximation leaves a [varying current](JabinWang/ExistenceCriticalDrift.lean)
whose convergence follows from that control. The interaction is the
original distribution throughout. The [compact solution](JabinWang/CriticalCompact.lean)
has the prescribed measurable initial value. The
[closed representative](JabinWang/Proposition1FormBound.lean) keeps
the initial law, symmetry when present and all the moment inequalities.

An [explicit choice](JabinWang/CurrentEnvelope.lean) of coefficient in
the shifted estimate is
```math
\delta=e^{-4(1+A)T}\min(1,\sigma_N/2),\qquad
A=N\|\mathrm{div}\,F\|_\infty+
\frac{Nd}{2\sigma_N}
\left(\frac{N-1}{N}\,2\|\mathrm{div}\,K\|_{\dot W^{-1,\infty}}\right)^2 .
```
Here the negative norm uses the entrywise convention. A
[separate bound on the vector potential](JabinWang/KernelSplitDivergence.lean)
removes the solenoidal part of the interaction from *A*. The factor
$(N-1)/N$ uses the zero diagonal. The coefficient is uniform in the
initial density at fixed *N* and can decay with *N*.

[**`CriticalLaws`**](JabinWang/CriticalLaws.lean) selects all particle
laws and gradients before the reference is specified.
[**`corollary1_from_initial_of_form_bound`**](JabinWang/CriticalChaos.lean)
gives uniform convergence of the normalized relative entropy and, under
eventual symmetry, of the fixed marginals. The conclusion includes
growing orders under the weighted initial entropy and diffusivity
conditions. The reference regularity need only include the single
finite exponent used by Theorem 1.

The [four-dimensional checks](Checks/FormCritical.lean) use a kernel
with nonzero divergence and a component transverse to the shear.
One drift lies in weak *L*<sup>2</sup> but has infinite second moment. The second
combines an inverse square singularity in three transverse variables
with a smooth compressing component. Its speed lies outside weak *L*<sup>2</sup>
and still satisfies the quadratic bound. Both give the conclusions
above at each positive particle count.

### The two-particle product in (10)

[**`proposition1_ten`**](JabinWang/Proposition1Ten.lean) takes the
same hypotheses as (9) and assumes exchangeability almost everywhere
in time. For any two distinct labels, let *ρ*<sub>*N*, 2</sub> denote their
ordered marginal. Write *J*<sub>*s*</sub>(*φ*) for

```math
\int_0^s\!\int_{\Pi^{2d}}\varphi(u,x,y)\,K(x-y)\,
\rho_{N,2}(u,x,y)\,dx\,dy\,du.
```

The [test class](JabinWang/PairSobolev.lean) uses periodic measurable
lifts with weak first-position derivatives. Both $|\varphi|$ and
$|\nabla_x\varphi|$ must be bounded almost everywhere by a common
time envelope *M* with $\int_0^T M^2\le 1$. The estimate needs no
derivatives in *y*. With the Frobenius convention for matrix potentials,

```math
|J_s(\varphi)|\le
\|K\|_{\dot W^{-1,\infty}}
\left(1+s+\frac{2S(\rho_N(0))}{N\sigma}
+\frac{s\|\mathrm{div}\,K\|_{\dot W^{-1,\infty}}^2}{\sigma^2}
+\frac{2s\|\mathrm{div}\,F\|_{L^\infty}}{\sigma}\right).
```

The proof [smooths the spatial test on each slice](JabinWang/PairSliceTest.lean),
then constructs a [weighted displacement density](JabinWang/PairDisplacement.lean)
in *W*<sup>1, 1</sup>. [The product](JabinWang/PairProduct.lean) uses the
original marginal law. Every [admissible smooth kernel approximation](JabinWang/CanonicalRegularization.lean)
gives the same limit. When the kernel has an integrable density and
the weighted product is integrable, this agrees with the ordinary
integral. For the [singular line example](Checks/LinePair.lean)
and the test $\cos(2\pi(x_2-y_2))/(2\pi)$, the vector at time one
is exactly $(1/(2\pi),0)$.

[**`proposition1_ten_average`**](JabinWang/PairAverage.lean) defines
the product for every pair without any permutation hypothesis. Choose
one partner different from each particle. The same bound holds for
the average of the lengths over those *N* ordered pairs. Exchangeability
makes the marginal laws identical, which gives (10) for each pair.

#### Why the specified pair needs a symmetry hypothesis

[The counterexample](Checks/LabelCounterexample.lean) concerns the literal
fixed-label interpretation of (10) without an exchangeability convention.
Take *T* = 1, *N* ≥ 100000, $\sigma_N=\sigma=10^{-4}$, *F* = 0, and
the smooth divergence-free shear $K(x,y)=(2\pi\cos(2\pi y),0)$.
Its [negative norm](Checks/LabelShear.lean) is positive and at most one.
Writing *y*<sub>*i*</sub> for the second coordinate of particle *i*, use
$u=\cos(2\pi(y_1-y_2))$ and $p_N=1+0.9u$. This [strictly positive
smooth density](Checks/LabelMode.lean) has entropy at most one.

For **every** entropy solution starting from this law,
[testing (6)](Checks/LabelMoment.lean) with $(1-t)u$ gives a time
integral of the moment of at least 2/5. Thus the constant unit test
in (10) gives a left side greater than 12/5, while its right side
is at most 11/5. Existence still holds, and the averaged estimate
above applies. The calculation uses no uniqueness principle.

In fact [testing with the backward heat mode](Checks/LabelEvolution.lean)
gives the moment $0.45\exp(-8\pi^2\sigma_N t)$ at each time on the
closed representative. [The distinguished pair](Checks/LabelPersistence.lean)
stays at least 2/5 away from the uniform product in *L*<sup>1</sup>, even though
the relative entropy per particle is at most 1/*N* throughout the
interval. This also explains the role of symmetry in (12) and in the
marginal conclusion of Corollary 1.

[**`proposition1_operator`**](JabinWang/PairOperator.lean) extends
(10) to the [linear space of tests](JabinWang/PairTestSpace.lean)
with finite *L*<sup>2</sup> time envelope. The right hand side is multiplied
by the [seminorm](JabinWang/PairSeminorm.lean) obtained by taking the
infimum of $`\|M\|_{L^2}`$ over all such envelopes. The map respects
almost everywhere equality on the time-space cylinder. Its
[construction and linearity](JabinWang/PairLinearity.lean) hold even
without exchangeability.

## Theorem 1 and Section 2

[Theorem 1 on the torus](JabinWang/Theorem1Compact.lean) compares the
joint density *ρ*<sub>*N*</sub> to the product of the one-particle density *r*.
Here $`k=\|K\|_{\dot W^{-1,\infty}}+\|\mathrm{div}\,K\|_{\dot W^{-1,\infty}}`$
uses the infima of the componentwise essential bounds in Definition 1.

```math
H_N(t)=\frac1N\int \rho_N(t,X)
\log\frac{\rho_N(t,X)}{\prod_i r(t,x_i)}\,dX,
```

```math
H_N(t)\le e^{M(k+k^2)t}
\left(H_N(0)+\frac1N+M(1+t(1+k^2))|\sigma-\sigma_N|\right).
```

For a Lean statement displaying the product, integral and upper bound
explicitly, see [`theorem1_integral`](JabinWang/Theorem1Integral.lean).
The [extended version](JabinWang/Theorem1Closed.lean) also covers
infinite initial entropy. A [quadratic viscosity estimate](#quadratic-diffusivity-error)
allows the particle diffusivity to approach the limit from either side.

### From initial densities to propagation of chaos

[**`theorem1_from_initial`**](JabinWang/Theorem1Existence.lean)
first constructs a solution by Proposition 1 and then proves the
comparison with every admissible reference. The law and its weak
gradient are fixed before the reference, its lower bound and its
diffusivity are specified. The bounded-field version is a special case
of [`theorem1_from_initial_of_multiplier`](JabinWang/Theorem1Existence.lean).
The [speed criterion](JabinWang/MultiplierExistence.lean) gives the
same conclusion using one bounded vector potential and also supplies
Theorem 1 for the constructed density. These conditions enter only in
constructing a solution. The comparison with a given entropy solution
still uses bounded divergence alone.

The variants with suffix `_of_multiplier` cover
[initial densities](JabinWang/InitialFamily.lean),
[initial relative entropy and Corollary 1](JabinWang/InitialRelative.lean),
and the [first-order reference](JabinWang/Theorem1W1InitialLimit.lean).
For example, take the shear $F=(y^{-1/2},0)$ on the unit square and
bias a uniformly chosen particle by $1/(2\sqrt y)$. The
[construction](Checks/InitialShearUnrestricted.lean) works for **any**
interaction satisfying the two negative Sobolev conditions. For each
label, both the essential limit of the speed moment and its time average
diverge at zero for **every** entropy solution with these data. The
[exchangeable family](Checks/InitialShearRates.lean) satisfies
$H_N\le C/N$ and marginal *L*<sup>1</sup> error at most $\sqrt{2kC/N}$ on
[0, *T*] relative to the uniform reference when *σ*<sub>*N*</sub> is bounded
below by a positive constant and $N(\sigma_N-\sigma)^2$ stays bounded.

[**`theorem1_family_from_initial`**](JabinWang/InitialFamily.lean)
works for a sequence of initial densities *p*<sub>*N*</sub> and arbitrary positive
diffusivities *σ*<sub>*N*</sub>. Each solution [realizes its own traces](JabinWang/SelfTraces.lean)
throughout the closed interval. For *σ*<sub>*N*</sub> ≥ *σ*,
[`InitialFamily.inequality`](JabinWang/InitialInequality.lean)
proves the displayed real inequality with *p*<sub>*N*</sub> in the initial entropy
and in the coefficient. It also proves integrability of the weighted
log ratio. [The quadratic estimate](JabinWang/InitialEstimates.lean)
works for either ordering of the diffusivities.

[**`corollary1_from_initial`**](JabinWang/InitialRelative.lean)
takes initial densities with finite relative entropy per particle
$H_N(0)\to0$ and $\sigma_N\to\sigma>0$. The maximum error measured
by the time supremum of *H*<sub>*N*</sub> tends to zero. With exchangeable data,
[**`InitialFamily.growing`**](JabinWang/InitialChaos.lean) gives
uniform *L*<sup>1</sup> convergence of the *k*<sub>*N*</sub>-particle marginals whenever

```math
k_N/N\to0,\qquad k_N H_N(0)\to0,\qquad k_N(\sigma_N-\sigma)^2\to0.
```

The [weighted comparison](JabinWang/WeightedChaos.lean) allows different
rates for these three limits. For [product initial data](JabinWang/ProductChaos.lean)
and equal diffusivities, put *A* equal to `FirstOrder.quadraticGrowth`
at *σ* and $C=e^{AT}-1$. Then on [0, *T*],
$H_N\le C/N$ and the marginal error is at most $\sqrt{2k C/N}$
for every selection of *k* labels. These bounds compare to the
continuous reference obtained from the reference equation.

- [`corollary1_biot_savart`](JabinWang/VortexChaos.lean) gives the same
  result for the ordinary pair integrals in the vortex system. The
  [moving heat profile](Checks/VortexProduct.lean) has a nonzero
  induced velocity and an interaction with neither component in *L*<sup>2</sup>.
- For [incompressible drifts](JabinWang/IncompressibleChaos.lean)
  and the uniform reference the entropy supremum equals the initial
  value. [The parity example](Checks/ParityChaos.lean) gives
  $H_N(0)=(\log 2)/N$ with a vacuum of volume 1/2.

### Stability and uniqueness of the reference equation

The following consequence compares two regular solutions of (2) with
the same external field and interaction. Write *u*, *v* for their continuous
representatives and *τ*, *σ* for their diffusivities. Assume *τ* > 0.
Let *b* > 0 be the lower bound of the second solution and *G* the bound
on both its density and gradient given by `FirstOrder.size`. Write *D*
for the one-particle relative entropy. With
*A* = `FirstOrder.quadraticGrowth κ τ b G`,
[theorem1_stability](JabinWang/Theorem1Stability.lean) proves
```math
 D(u_t\mid v_t)\le e^{At}\left(D(u_0\mid v_0)
  +\frac{(\sigma-\tau)^2}{2\tau}(dG/b)^2 t\right),\qquad 0\le t\le T.
```
Both stability and uniqueness use the same [bounded divergence
assumption](#external-divergence-and-the-particle-current) as Theorem 1.
They allow unbounded *F* and require no particle family.

#### Direct comparison

[theorem1_reference_bound](JabinWang/Theorem1Stability.lean) gives a
smaller upper bound. Write *L* = *G*/*b* and put
```math
 a=\|\mathrm{div}\,K\|_{\dot W^{-1,\infty}}+
 dL\|K\|_{\dot W^{-1,\infty}},\qquad
 B=d(a^2/\tau+2La).
```
With $R_B(t)=(e^{Bt}-1)/B$ for *B* > 0 and $R_0(t)=t$, it gives
```math
 D(u_t\mid v_t)\le e^{Bt}D(u_0\mid v_0)+
 R_B(t)\frac{d(\sigma-\tau)^2}{2\tau}L^2 .
```
The [time chain rule](JabinWang/TangentBalance.lean) integrates both
endpoint tangent inequalities for the scalar relative entropy. It applies
to the integrable time sources recovered from (2). After averaging over
space, [testing both fluxes](JabinWang/RelativeIdentity.lean) with
$\log(u/v)$ and 1−*u*/*v* cancels the common external field. The proof
also tests the difference of the velocity divergences with *u*−*v*.
The [convolution difference estimate](JabinWang/RelativeKernel.lean)
uses the infimum over potentials and the sum of the *L*<sup>1</sup> norms of the
coordinate derivatives of *u*−*v*. Each such norm is bounded by
```math
 \int u\,|\partial_j\log(u/v)|+L\|u-v\|_1 .
```
The [coordinatewise estimate](JabinWang/RelativeProduction.lean)
and Pinsker's inequality yield $D'\le BD+d(\sigma-\tau)^2 L^2/(2\tau)$
almost everywhere. The [time integration](JabinWang/RelativeGronwall.lean)
keeps both endpoints. The [shear check](Checks/RelativeShear.lean)
uses a field outside *L*<sup>2</sup>, a nonzero line interaction and evolving
heat profiles. It bounds the same entropy from both sides with a
quadratic factor in the diffusivity gap.

#### First order comparison with vacuum

[theorem1_energy](JabinWang/Theorem1Energy.lean) is a separate estimate
for two given solutions of the reference equation (2). It uses the two
negative Sobolev assumptions of Theorem 1 and bounded divergence of *F*.
The densities may vanish. Each solution only needs the compact flux
identity and [one bounded spatial derivative](JabinWang/InviscidSobolev.lean).
A [single Sobolev exponent](JabinWang/SingularSobolev.lean) in the paper's
hypothesis implies these bounds.

Write *u*, *v* for the continuous representatives and *τ*, *σ* for
their diffusivities, with *τ* > 0. Write *B*<sup>′</sup> for the bound on $|v|$
and *G*, *G*<sup>′</sup> for bounds on each coordinate derivative of *u*, *v*.
The selection argument uses *G* = *dC* and $G'=dC'$ if the original
weak derivative bounds are *C*, *C*<sup>′</sup>. Set
```math
 E(t)=\int |u_t-v_t|^2,\qquad
 J(t)=\int_0^t\int |\nabla u_s-\nabla v_s|^2\,ds .
```
Use $`k=\|K\|_{\dot W^{-1,\infty}}`$ and
$`l=\|\mathrm{div}\,K\|_{\dot W^{-1,\infty}}`$. For 0 < *α* ≤ *τ* put
```math
 a=dG'k+B'l,\qquad
 L=\|\mathrm{div}\,F\|_\infty+dGl+da^2/\alpha .
```
[SingularFlow.compare](JabinWang/SingularComparison.lean) proves that
one pair of representatives satisfies the following bound for every
such *α* and every $t\in[0,T]$.
```math
 E(t)+2(\tau-\alpha)J(t)\le e^{Lt}E(0)+
  R_L(t)\,d\frac{(\sigma-\tau)^2}{\alpha}(G')^2 .
```
Use *α* = *τ* to bound the density error or *α* = *τ*/2
to retain *τJ*(*t*). The [gradient integral](JabinWang/SingularTrace.lean)
is finite and agrees at every time with that of the original weak gradients.
The bound on the original densities holds almost everywhere in time,
and everywhere for continuous inputs.

The [selection](JabinWang/SingularFlux.lean) needs only the negative
norm of *K*. [Spatial smoothing](JabinWang/SingularDivergence.lean)
identifies the weak divergence on Lipschitz slices. Testing the
[averaged equations](JabinWang/SingularBalance.lean) gives the time
balance for *E*. [Absorbing the interaction difference](JabinWang/SingularInteraction.lean)
into the [diffusion](JabinWang/SingularDiffusion.lean) yields the
[derivative estimate](JabinWang/SingularRate.lean).

* `theorem1_weak_uniqueness` gives equality for common initial data and
  the same positive diffusivity. `theorem1_sobolev_uniqueness` specializes
  this to the paper's Sobolev class without a positive density floor.
* `theorem1_weak_limit` gives uniform convergence of the selected densities
  and strong space-time *L*<sup>2</sup> convergence of their gradients as the
  viscosities tend to a positive limit. The first order bounds must be
  uniform and the initial densities must converge in *L*<sup>2</sup>.
* The [line interaction check](Checks/VacuumLine.lean) has no integrable
  kernel representative, an external velocity outside *L*<sup>2</sup> and initial
  data $1+\cos(2\pi x_2)$. No uniform positive lower bound holds even
  almost everywhere on the time slab. The convolution at the origin
  is $e^{-4\pi^2\tau t}$.

These comparisons concern the reference equation only. The propagation
of chaos estimate below uses a positive reference density.

#### Comparison through a common particle law

`theorem1_stability_by_existence` uses [Proposition 1](JabinWang/ReferenceParticles.lean)
to construct a particle family with initial law $u_0^{\otimes N}$.
This construction assumes *F* ∈ *L*<sup>∞</sup>. For an existing family,
`theorem1_stability_of_particles` only needs bounded divergence.
Its positive diffusivities may converge to *τ* from either side,
and its initial normalized entropy relative to *u*<sub>0</sub> need only tend to zero.

The proof [chooses common traces](JabinWang/ParticleStability.lean) for
the two estimates. For any joint laws with $H_N(p_N\mid u)\to0$,
[LogDensity.change_limit](JabinWang/ChaoticReference.lean) gives
$H_N(p_N\mid v)\to D(u\mid v)$ when both targets have bounded logarithms.
Indeed the difference of entropies is the expectation of the
[label average](JabinWang/MeanObservation.lean) of $\log(u/v)$, whose
squared bias is at most $`2\|\log(u/v)\|_\infty^2 H_N(p_N\mid u)`$.
This argument does not use symmetry of the joint laws.

For the same initial law and diffusivity,
[theorem1_uniqueness](JabinWang/Theorem1Stability.lean) gives equality
almost everywhere for the input densities. The continuous representatives
agree pointwise, including at both endpoints. This statement concerns the
reference equation and makes no uniqueness claim for Definition 2.

### Theorem 1 from Definition 2

The main entry point is [`JabinWang.theorem1_compact`](JabinWang/Theorem1Compact.lean).
It takes the original field, kernel, and densities. The assumptions on
the two solutions are [`TorusReference`](JabinWang/TorusRegularity.lean),
[`CompactFluxEquation`](JabinWang/CompactFlux.lean) and
[`EntropySolution`](JabinWang/CompactEntropy.lean).
The conclusion [`Theorem1`](JabinWang/Theorem1Compact.lean) gives
representatives solving the same equations with the same bound at
**every** time in [0, *T*]. For the original densities, `Theorem1.inequality`
gives the displayed estimate almost everywhere. `Theorem1.continuous`
gives it at every time if the reference is continuous and the joint law
is continuous against smooth tests. For *T* = 0 see
[`theorem1_extended_zero`](JabinWang/Theorem1Extended.lean).

The stronger [`theorem1_closed`](JabinWang/Theorem1Closed.lean) also
proves the full dissipation inequality (8) at every time for the **same**
representatives, retaining the original weak gradient. The [terminal
slice test](Checks/TerminalSlice.lean) explains why a choice of trace
matters. Replacing just the last law of a uniform flow by a product of
probability densities on a strip preserves Definition 2. The assigned
value gives $H_N(T)=2>1/N$, whereas the selected law is uniform and
satisfies both inequalities.

For a class of drifts that agree with smooth coefficients on enough
test functions, [`theorem1_resolved`](JabinWang/Theorem1Resolved.lean)
upgrades (8) to equality and gives strong time traces. The
[additional hypotheses](#exact-balance-and-uniqueness-for-particle-solutions)
are separate from the main theorem.

Both equations act on one smooth space-time test periodic in space with
[compact time support](JabinWang/CompactTime.lean) in $(-\infty,T)$.
In [equation (6)](JabinWang/CompactParticle.lean) the regular term is
the integral of

```math
\partial_t\varphi + \sigma_N \Delta_X\varphi
  + \sum_i F(x_i)\cdot\nabla_i\varphi
```

against the time-position law. Its integrability on these tests implies
the local current condition. The interaction uses a single space-time
regularization limit per particle and component. The
[relative-coordinate identities](JabinWang/MovingRelative.lean)
apply to tests coupling all the positions and time.
[Disintegration](JabinWang/MovingDrift.lean) up to a good time after
the test support and [extension to the full interval](JabinWang/CompactDrift.lean)
identify the interaction with the integral of the slice actions.
The [product rule](JabinWang/RateProduct.lean) and
[cutoff argument](JabinWang/CompactBalance.lean) recover the initial
pairing. For finite initial entropy,
[`CompactEntropySolution.limits_closed`](JabinWang/ClosedDissipation.lean)
proves convergence of the regularizations in (6) and (8) on every initial
interval, even for moving tests without a cutoff at the last time. The
[shear example](Checks/Compact.lean) checks the complete implication
for an unbounded external field. The [line interaction](#a-singular-line-interaction)
also tests it with a nonzero singular distribution.

#### Independence of smooth kernel approximations

[`theorem1_approximation`](JabinWang/Theorem1Approximation.lean)
allows the singular terms to be defined by scalar limits of ordinary
integrals. Use smooth periodic kernels *K*<sub>*n*</sub> converging to *K* on smooth
periodic tests, with a uniform bound on *k*<sub>*n*</sub> in the two negative norms
above. The [canonical sequence](JabinWang/CanonicalRegularization.lean)
exists for every kernel in Theorem 1 and satisfies *k*<sub>*n*</sub> ≤ *k*. The
estimate uses *k* even when the sequence has a larger uniform bound.
There is no uniform pointwise bound on the kernels in the assumptions.

- In [equation (2)](JabinWang/FluxByApproximation.lean), take the limit
  after integrating the flux in both space and time. In
  [Definition 2](JabinWang/EntropyByApproximation.lean), take one limit
  of the residual of (6) per test and one limit of the summed divergence
  in (8) at almost every time.
- The proof keeps the laws fixed. It extends the
  [distributional actions](JabinWang/SobolevAction.lean) to *W*<sup>1, 1</sup>,
  constructs [weighted displacement densities](JabinWang/DisplacementTest.lean)
  in that space, and proves [convergence](JabinWang/KernelConvergence.lean)
  on those densities. For the reference flux, the
  [convolution bound](JabinWang/ConvolutionStability.lean) supplies an
  integrable majorant. This argument does not require solving an
  approximating PDE.
- At finite initial entropy the scalar formulation is equivalent to
  the compact test formulation. The [same representatives](JabinWang/ApproximationEstimate.lean)
  work for **all** admissible approximations, including the dissipation
  inequality at *T*. The [two checks](Checks/Approximation.lean) cover
  the line kernel with $k_n\le 1/2$ and a cosine interaction whose
  summed divergence converges to minus the strictly positive Fisher
  information.

#### Ordinary integrals for unbounded kernels

When *K* and its distributional divergence *D* are periodic *L*<sup>1</sup>
functions, [`theorem1_functions`](JabinWang/Theorem1Functions.lean)
takes the equations with ordinary Lebesgue integrals. The two negative
Sobolev assumptions are unchanged. The proofs cover the following steps.

- [Equation (2)](JabinWang/IntegrableFlux.lean) uses
  $`\int K(y)r(s,x-y)\,dy`$. The convolution exists at every position on
  each Sobolev slice and equals the distributional convolution there.
- [Equation (6)](JabinWang/FunctionEquation.lean) uses the individual
  off-diagonal products $K_a(x_i-x_\ell)\partial_{i,a}\varphi$.
  [Inequality (8)](JabinWang/FunctionDissipation.lean) uses
  $D(x_i-x_\ell)$. Each product must be integrable against the
  time-position law on the interval where it is used. Neither equation
  assumes convergence of any mollification.
- [`FunctionEstimate`](JabinWang/FunctionEstimate.lean) provides a
  common choice of representatives. The relative entropy estimate holds
  on [0, *T*]. The ordinary dissipation inequality holds for *s* < *T* and
  at *T* if its divergence terms are integrable there. The distinction
  at *T* concerns the ordinary integrals in (8) only.
  `FunctionEstimate.inequality` gives the estimate for the input densities
  almost everywhere, and `FunctionEstimate.continuous` gives it at
  every time for continuous traces.

There is a useful sufficient condition for **automatic absolute
convergence**. If $|k|$ minus its mean is the divergence of a bounded
field, [`AbsolutePotential.integrable`](JabinWang/AbsolutePotential.lean)
uses positivity of the mollifier and Fatou's lemma to control $|k|$
under the displacement law. With finite initial entropy, applying
this condition to *k* = *D* alone gives integrability through *T* in (8).
Applying it also to each component of *K* gives
[`functionEntropySolution_iff_compact`](JabinWang/AbsoluteInteraction.lean),
an equivalence of the two versions of Definition 2. This sufficient
condition is separate from the hypotheses of `theorem1_functions`.

#### A nonuniform stationary law

For any smooth periodic even potential *W*, take *F* = 0, $K=2\nabla W$,
*σ*<sub>*N*</sub> = 1 and 0 < *σ* ≤ 1. The reference is the uniform density.
The [Gibbs law](Checks/GibbsDensity.lean) is

```math
p_N(X)=Z_N^{-1}\exp\left(\frac1N\sum_{i,\ell}W(x_i-x_\ell)\right).
```

[Differentiating the two occurrences of each particle](Checks/GibbsEnergy.lean)
gives the exact drift in (6). The [stationary equation](Checks/StationaryEquation.lean)
and [detailed balance identity](Checks/DetailedBalance.lean) verify the
particle hypotheses. The [application of Theorem 1](Checks/GibbsTheorem.lean)
also checks that the ordinary integrated divergence in (8) equals
**minus** the cumulative Fisher information, with no diagonal contribution.
For $W(x)=\cos(2\pi x_j)$ and *N* ≥ 2, the [strict inequalities](Checks/CosineTheorem.lean)
give positive relative entropy, a finite upper bound at every time and
strictly negative integrated divergence at every positive time.
Every [one-particle marginal](Checks/GibbsMarginal.lean) is exactly
uniform. Hence the positive entropy measures correlations between particles.

#### Free energy along a reversible particle evolution

Assume *F* = 0 and that the empirical drift is the gradient of a smooth
periodic [potential](JabinWang/ReversibleInteraction.lean) *U* on configuration space.
Write *P*<sub>*s*</sub> for the joint law with density *p*<sub>*s*</sub>, $H(s)=\int p_s\log p_s$
for the total entropy and *u* for the score extended by zero on the
vacuum. At diffusivity *τ* > 0, the [solution from Proposition 1](JabinWang/ReversibleEvolution.lean)
satisfies, for every $s\in[0,T]$,
```math
\tau H(s)-\mathbb E_{P_s}U
+\int_0^s\mathbb E_{P_r}|\tau u-\nabla U|^2\,dr
\le \tau H(0)-\mathbb E_{P_0}U.
```
The [weak equation](JabinWang/ReversibleTesting.lean) tested on *U*
evaluates the interaction as the integrated squared force.
[Integration by parts](JabinWang/JointScorePrefix.lean) identifies
the Laplacian pairing with the integrated divergence in (8).
[Completing the square](JabinWang/ReversibleFreeEnergy.lean) then
gives the inequality using the original weak gradient. No regularity
of *p*<sub>*s*</sub> at either endpoint is needed for the integration by parts.

With uniform initial data and $\int U=0$ this gives
$0\le\tau H(s)\le\mathbb E_{P_s}U$. A complementary
[lower estimate](JabinWang/EntropyDeficit.lean) controls decreases in
nonnegative observables. For *f* ≥ 0 with finite second moment under
the reference probability *μ*, a density *p* of finite entropy and
$`\int pf\,d\mu\le\int f\,d\mu`$,
```math
\left(\int (1-p)f\,d\mu\right)^2
\le 4\left(\int f^2\,d\mu\right)\left(\int p\log p\,d\mu\right).
```

#### Why the finite particle term is necessary

[`sharp_family`](Checks/RepulsionFamily.lean) takes the same diffusion
*σ* > 0 in both equations, zero external field, and the uniform
initial product. The uniform reference stays constant. For any
coordinate *j* of the torus take
```math
W(x)=-\cos(2\pi x_j),\qquad K=2\nabla W,\qquad
U(X)=1+\frac1N\sum_{i,\ell}W(x_i-x_\ell).
```
The family satisfies Proposition 1 and Theorem 1. For every *N* ≥ 2
and every $s\in[0,T]$ its normalized entropy obeys
```math
c_\sigma\frac{\min(s,1)^2}{N}
\le H_N(s)\le C_\sigma\frac{\min(s,1)^2}{N}.
```
The [positive lower constant and the upper constant](Checks/RepulsionEntropy.lean)
are independent of the dimension, horizon and particle count.
In particular $NH_N(s)$ cannot tend to zero at any fixed *s* > 0.
This isolates the 1/*N* term in Theorem 1 even when the initial
relative entropy and the diffusivity error both vanish.

Write *r* = 8*π*<sup>2</sup> and $G=|\nabla U|^2$. The
[diagonal correction](Checks/RepulsionLaplacian.lean) gives
$\Delta U=-rU$. Under the independent uniform law the
[exact mean](Checks/RepulsionVariance.lean) of *G* is $r(N-1)/N$.
The [trigonometric estimates](Checks/RepulsionForce.lean) give
$G\le2r(1-U)$ and $\mathbb E_0(1-U)^2\le4$. In particular
$\mathbb E_0 G^2\le16r^2$.

For $D(s)=\mathbb E_{P_s}U$, free energy and the one-sided entropy
bound give $\sigma H(s)\le D(s)$ and $D(s)^2\le16H(s)$.
The [exponentially weighted weak equation](JabinWang/RepulsiveBalance.lean)
is the integral form of $D'=-\sigma rD+\mathbb E_{P_s}G$.
The [force estimate](JabinWang/RepulsivePotential.lean) supplies
$\mathbb E_{P_s}G\ge r/4-64rH(s)$, so
$D(s)\ge r(1-e^{-bs})/(4b)$ with $b=\sigma r+64r/\sigma$.
For the upper bound, $D(s)\le 2rs$ in (8) yields
$H(s)\le r^2s^2$. The [general estimate](JabinWang/RepulsiveRate.lean)
applies to any smooth joint potential with the stated eigenfunction,
moment and force bounds.

#### A nonstationary reference and a singular force

For a [smooth positive periodic density](JabinWang/SmoothReference.lean),
[`theorem1_smooth_reference`](JabinWang/SmoothReferenceFlux.lean) accepts
the expanded equation (2) almost everywhere. The kernel and its divergence
act directly on the smooth reflected density. [Time integration by parts](JabinWang/SmoothReferenceTime.lean)
recovers the initial term. This supplies all reference assumptions of
`theorem1_closed` and keeps the given reference at every time.

The [heat profile](Checks/HeatProfile.lean) in two dimensions is

```math
r(s,x)=1+\tfrac12 e^{-4\pi^2\sigma s}\cos(2\pi x_2).
```

Its mass is one and its lower bound is 1/2. Both the time derivative
and the gradient are nonzero somewhere at every finite time. The
[singular line interaction](#a-singular-line-interaction) gives
$`K*r=(r-1,0)`$, which is nonzero at the origin. This velocity and the
unbounded horizontal shear are tangent to the level sets of *r*.
[Theorem 1 applied to the uniform particle law](Checks/HeatTheorem.lean)
gives $0<H_N(s)\le U(s)<\infty$ throughout [0, *T*] for every *N* ≥ 1
and $0<\sigma\le\sigma_N$, where *U* is the displayed upper bound.

#### Compression and singular interactions in the same system

[This instance of Theorem 1](Checks/CompressibleTheorem.lean) uses
the line distribution, *σ*<sub>*N*</sub> = 1, *σ* = 1/2 and the stationary laws

```math
p(x)=1+\tfrac12\cos(2\pi x_2),\qquad
\rho_N=p^{\otimes N},\qquad r=\tfrac89 p^2.
```

The [velocity](Checks/CompressibleField.lean) adds
$\partial_2\log p$ in the vertical direction to the singular shear.
It lies outside *L*<sup>2</sup>. The [divergence norm](Checks/CompressibleSize.lean)
is exactly 4*π*<sup>2</sup>, attained at $x_2=1/2$. The
[weak divergence proof](JabinWang/DivergencePerturbation.lean) treats a
smooth perturbation of any drift in the hypothesis of Theorem 1.

In [both equations](Checks/CompressibleEquation.lean) the vertical
flux balances diffusion. For the singular term in (6), the
[product test](Checks/TangentialKernel.lean) moves the density into
the horizontal derivative before taking the regularization limit.
The [entropy production](Checks/CompressibleProduction.lean) satisfies

```math
\int_0^s\int \frac{|\nabla_X\rho_N|^2}{\rho_N}
= -\int_0^s\int \rho_N\sum_i\mathrm{div}\,F(x_i)
\ge \frac{Ns\pi^2}{3}.
```

The [cosine expectations](Checks/CompressibleReference.lean) are
1/4 under *p* and 4/9 under *r*. They give $H_N\ge49/2592$.
The upper bound in Theorem 1 is finite for every *N* ≥ 1 and throughout
the closed interval.

#### Extended integrals

- [`EntropySolution`](JabinWang/CompactEntropy.lean) requires
  no separate finiteness assumptions on entropy or Fisher information.
  [Inequality (8)](JabinWang/ExtendedDissipation.lean) uses the extended
  reals for the signed divergence terms. Its [Fisher integral](JabinWang/ExtendedFisher.lean)
  has value zero at simultaneous zeros of density and gradient, and
  infinite integrand at a nonzero gradient in vacuum.
- [`particleKL`](JabinWang/ParticleKL.lean) divides Mathlib's KL divergence
  of the two probability measures by *N*. The [density formula](JabinWang/DensityKL.lean)
  proves that finiteness is equivalent to integrability of the logarithmic
  expression above. A [test with strictly positive laws](Checks/InfiniteKL.lean)
  shows why the real integral alone is insufficient for divergent entropy.
- The [initial reference trace](JabinWang/KLUpper.lean) has bounded
  logarithm. Thus finite initial relative entropy is equivalent to finite
  initial entropy relative to volume. If these are infinite, the right
  side is infinite and the bound is vacuous. If they are finite, (8)
  forces finite entropy, finite Fisher information and the vacuum
  condition at almost every observation time. The right side then
  agrees with the real-valued formula and the selected laws have the
  trace properties described below. [Tests](Checks/Extended.lean) include
  the unbounded shear, a zero time interval and both vacuum conventions.

#### Closing the entropy inequality

Starting from (8) at almost every time and finite initial entropy,
the [energy estimate](JabinWang/EntropyBudget.lean) absorbs half the
diffusion to bound the cumulative Fisher information uniformly in time.
[Exhaustion by shorter intervals](JabinWang/FisherEndpoint.lean) proves
finiteness and measurability up to *T*. Consequently the two integrated
divergences and the Fisher integral are [continuous functions of the
endpoint](JabinWang/ClosedProduction.lean). Passing the **original**
inequality to a [weak cluster law](JabinWang/TraceDissipation.lean) by
lower semicontinuity retains the coefficient *σ*<sub>*N*</sub> in (8).
The [closed entropy solution](JabinWang/ClosedDissipation.lean) records
this inequality in extended reals, along with the finite formulas and
convergence of the singular actions when the initial entropy is finite.
No uniqueness of terminal traces is used.

#### Finite initial entropy

[`theorem1_integral`](JabinWang/Theorem1Integral.lean) takes exactly the
hypotheses of `theorem1_closed`. It proves that integrability of the
initial integrand in (11) is equivalent to the conjunction of

- the real integral estimate, including integrability, almost everywhere
  for the supplied densities, and
- the same estimate and finite dissipation terms at every time for a
  single pair of representatives solving the two equations.

The reverse implication uses the selected traces at zero. This prevents
a divergent integral from contributing Lean's default real value of zero.

[`JabinWang.theorem1_definition2`](JabinWang/Theorem1Definition2.lean)
uses a time-slice formulation. The equivalence
[`compactEntropySolution_finite_iff`](JabinWang/CompactEntropy.lean)
recovers its particle assumptions from Definition 2 and finite initial entropy.
[`theorem1_extended`](JabinWang/Theorem1Extended.lean) uses the same
time-slice equations with extended integrals.
`FirstOrder.Conclusion.inequality` gives the displayed formula.
The `ae` field also proves integrability of the log ratio. The
`traces` field constructs representatives solving the same equations
with the same upper bound at every time in [0, *T*].

- [`WeakEntropySolution`](JabinWang/WeakDefinition2.lean) specifies the
  initial probability density separately. At positive times, positivity
  and unit mass need hold only almost everywhere. The [particle
  equation](JabinWang/InteriorParticle.lean) and [reference flux
  equation](JabinWang/InteriorFlux.lean) use time tests supported before *T*.
- The [weak gradient](JabinWang/DistributionGradient.lean) is tested in
  space and time. The finite Fisher integral gives local integrability.
  The [countable density argument](JabinWang/JointTestDensity.lean) uses
  the restrictions of both a test and its partial to the closed cube.
  This recovers the gradient identity for all tests on the same good slices.
- [Changing a density on null sets](JabinWang/VersionEquation.lean)
  preserves the regular current, both singular pairings and the Fisher
  integral. The [selected reference](JabinWang/ReferenceVersion.lean)
  satisfies the original flux equation, with unchanged first-order size.
  The particle law is weakly continuous before *T*. The [terminal
  construction](#compactly-supported-time-tests) selects a cluster law.
- [`theorem1_definition2_continuous`](JabinWang/Definition2Traces.lean)
  gives the estimate at every time for the original densities when the
  reference is continuous and the joint law is continuous against smooth
  periodic tests. The [exceptional slice check](Checks/Definition2.lean)
  verifies recovery of the uniform law from a representative with a
  negative value on the entire terminal slice.

### Theorem 1 with only first spatial derivatives

The extension [`theorem1_w1`](JabinWang/Theorem1W1.lean) replaces
`TorusReference` by [`Inviscid.W1Reference`](JabinWang/InviscidSobolev.lean).
For almost every time the density lies between *c* > 0 and *B*, and its
periodic weak first derivatives have a common essential bound *C*.
The initial mass and the two weak equations are unchanged. The kernel
and its divergence still belong to *W*<sup>−1, ∞</sup>. The external field
satisfies the same distributional divergence hypothesis as in Theorem 1.

| Entry point | Conclusion |
| --- | --- |
| [`theorem1_w1`](JabinWang/Theorem1W1.lean) | The paper's coefficient and the all-time version of (8) for $0<\sigma\le\sigma_N$, allowing infinite initial entropy |
| [`theorem1_w1_inequality`](JabinWang/Theorem1W1.lean) | The displayed estimate for the supplied densities at almost every time |
| [`theorem1_w1_quadratic`](JabinWang/Theorem1W1.lean) | The shifted estimate for *σ*<sub>*N*</sub> > 0, including *σ* = 0 |
| [`theorem1_w1_continuous`](JabinWang/Theorem1W1.lean) | Both bounds on the given continuous traces, including *T* |
| [`theorem1_w1_uniform`](JabinWang/Theorem1W1Uniform.lean) | Choose the reference before the particle system |
| [`theorem1_w1_fisher`](JabinWang/Theorem1W1Fisher.lean) | For finite initial entropy, choose one particle trace before all comparisons |
| [`theorem1_w1_balance`](JabinWang/Theorem1W1Balance.lean) | Exact production, including the defect in (8) and the original weak scores |

The proof first tests a [smooth comparison profile](JabinWang/ComparisonResidual.lean)
and keeps its signed residual in the equation. [Transposing the matrix
term](JabinWang/ComparisonTranspose.lean) removes the second derivatives
from the interaction. [Time averages and mollification](JabinWang/ComparisonWeak.lean)
then preserve the lower bound, mass and the [intrinsic gradient
bound](JabinWang/ComparisonSize.lean). Only the heat term needs a weak
limit. The residual cancels by the reference equation. An [integral
identity](JabinWang/ComparisonLaw.lean) extends to the terminal time
using the particle trace. The reference also satisfies a [moving test
identity](JabinWang/SingularFull.lean) with both boundary terms.

Write *τ* = *σ*<sub>*N*</sub>, let *D* be the defect in (8) and let *I*<sub>*N*</sub>(*s*) be
the normalized relative Fisher information integrated from 0 to *s*.
With *G* the intrinsic first-order bound, $L=dG/c$ and *A* as in the
next section, [`RoughReference.Estimate.bound`](JabinWang/ComparisonFisher.lean)
gives

```math
H_N(s)+\frac{D(s)}{N}+\left(\xi-\frac{\theta}{2}\right)I_N(s)+\frac1N
\le e^{As}\left(H_N(0)+\frac1N+\eta L^2s\right)
```

whenever $0<\theta\le 2\xi$, *ξ* ≤ *τ*, *η* ≥ 0 and
$(\sigma-\tau)^2\le4(\tau-\xi)\eta$.
For *σ* ≤ *τ* take *ξ* = *σ*, $\eta=|\sigma-\tau|/4$ and
*θ* = 2*σ* to [recover the paper's bound](JabinWang/ComparisonLinear.lean)
when *σ* > 0. For unequal diffusivities the quadratic choice is
*ξ* = *τ*/2, $\eta=(\sigma-\tau)^2/(2\tau)$. At equal diffusivities
one may keep *ξ* = *τ* with *η* = 0.

[Corollary 1 with first derivatives](JabinWang/Theorem1W1Rate.lean)
gives an explicit constant *L* independent of *N*. If
$H_N(0)\le H/N$, $(\sigma-\tau_N)^2\le S/N$ and
$\tau_N\ge\theta>0$, the entropy is bounded by *L*/*N* and, for
exchangeable laws, the *k*-particle marginal error in *L*<sup>1</sup> is at most
$\sqrt{2kL/N}$. The bounds hold for the essential time supremum and for
the ordinary supremum of the selected continuous curves. The integrated
relative Fisher information also has an $O(1/N)$ bound for every
gradient witness in Definition 2.

The [qualitative limit](JabinWang/Theorem1W1Chaos.lean) only uses
convergence of the initial normalized entropy to zero and convergence
of *τ*<sub>*N*</sub> to a positive *σ*. The [same selected
curves](JabinWang/Theorem1W1Family.lean) work for all marginal orders
and all times. With bounded *F*, [Proposition 1 supplies such a
family](JabinWang/Theorem1W1Product.lean) with independent initial
particles, exchangeability and zero initial error.

#### Adding a distributional drift to the reference equation

A separate extension adds $D_j=\sum_k\partial_k A_{jk}$ to *F*<sub>*j*</sub>,
where *A* is a time-independent bounded skew matrix on the torus.
Its [periodic representative](JabinWang/SkewRepresentative.lean)
can be chosen everywhere skew without increasing the essential bound.
The [distributional divergence](JabinWang/SkewFlux.lean) of *D* is zero.

The weak action of *D* on a density *r* and a smooth test *ψ* is
$\int\nabla r\cdot A\nabla\psi$. The [compact reference equation](JabinWang/SkewReferenceFlux.lean)
therefore uses the flux $(\sigma I+A)\nabla r$. It
[reduces to the original equation](JabinWang/SkewReferenceZero.lean)
when *A* = 0. A positive spatial *W*<sup>1, ∞</sup> solution still admits a
[continuous representative](JabinWang/SkewReferenceTrace.lean).

[Division by the density](JabinWang/SkewLogParts.lean) leaves the same
quadratic term $\sigma |\nabla\log r|^2$ because $v\cdot Av=0$.
[Time averages](JabinWang/SkewAverage.lean) commute with the matrix.
In the [weak limit](JabinWang/SkewHeatLimit.lean), the pairing of the
heat operator of the smoothed logarithm and the skew action of the
particle gradient converge together. The resulting
[comparison principle](JabinWang/SkewClosure.lean) passes a smooth
comparison through both approximations.

In the [two-interface example](Checks/SkewStrip.lean) the added velocity
is the difference of two horizontal line measures and has no *L*<sup>1</sup>
density. The [nonconstant reference](Checks/SkewReference.lean) also
has a singular interaction and an unbounded ordinary external velocity.

#### Particle traces with a distributional external drift

In the [particle equation](JabinWang/SkewParticle.lean) the additional
term on [0, *s*] is
```math
\sum_i\int_0^s\int \nabla_i\rho_N\cdot A(x_i)\nabla_i\varphi\,dX\,dt.
```
The weak density gradient appears with respect to volume. There is
no product of a measure-valued velocity with a pointwise value of the
density. The divergence in (8) is still $`f=\mathrm{div}\,F`$.

Starting from finite initial entropy, [the Fisher bound](JabinWang/SkewFisher.lean)
holds up to *T*. The [selected representative](JabinWang/SkewSelection.lean)
satisfies [the entropy inequality at every time](JabinWang/SkewDissipation.lean)
and the [weak particle equation](JabinWang/SkewPrefix.lean) on every
[0, *s*] with *s* < *T*. At *T* the [exact condition](JabinWang/SkewTerminal.lean)
for testing up to both endpoints is integrability of *F*(*x*<sub>*i*</sub>) against
the space-time law for every *i*. Under this condition the law is
[continuous against bounded measurable observables](JabinWang/SkewClosed.lean)
on the closed interval. A bounded divergence potential for the centered
function $|F|$ suffices.

The [terminal slice test](Checks/SkewSelected.lean) changes one particle's
law at *T* in the two-interface example. Compact tests still hold, the
altered endpoint fails the integrated equation, and the selected law
recovers the uniform density even at *T*.

#### Theorem 1 with a common distributional velocity

[**`theorem1_skew`**](JabinWang/Theorem1Skew.lean) proves the entropy
bound when both equations have the additional velocity
$D_j=\sum_k\partial_k A_{jk}$ described above. The same file proves
the result under one finite Sobolev exponent or only first-order
regularity. The [reference](JabinWang/SkewUniform.lean) can be chosen
before specifying the particle count, the particle law or its
diffusivity. It satisfies the [moving test identity](JabinWang/SkewReferenceFull.lean)
with unrestricted endpoint values.

The [logarithmic test](JabinWang/SkewSteps.lean) against a smooth
comparison profile *v* contributes the scalar
```math
 Z(s)=\sum_i\int_0^s\int\nabla_i\rho_N\cdot
       A(x_i)\nabla\log v(t,x_i)\,dX\,dt.
```
The [signed identity](JabinWang/SkewComparison.lean) keeps *Z* together
with the tested heat operator until the reference approximation has
converged. These terms cancel the prescribed primitive. In particular
the entropy growth constant and viscosity error contain no norm of *A*.
The [production law](JabinWang/SkewLaw.lean) holds through the terminal
time. The [relative Fisher estimate](JabinWang/SkewEndpoint.lean)
uses the original weak gradients and the intrinsic essential bound
on the reference gradient.

[**`Skew.Comparison.inequality`**](JabinWang/SkewResult.lean) gives the
displayed bound for the input densities almost everywhere. With
continuous traces the linear and quadratic estimates apply at every
time. [**`theorem1_from_skew`**](JabinWang/Theorem1Skew.lean) recovers
the original `Theorem1` statement at *A* = 0. The
[two-interface test](Checks/SkewEstimate.lean) uses a lacunary heat
profile outside the second-order regularity class.

#### Constructing the particles with a distributional velocity

[**`theorem1_skew_from_initial_of_multiplier`**](JabinWang/Theorem1SkewInitial.lean)
starts from any finite-entropy initial probability density. The
ordinary part of the velocity satisfies the field multiplier condition,
which includes bounded velocities. The [constructed law](JabinWang/SkewConstruction.lean)
has a strong initial trace and solves the weak equation on every closed
prefix. It preserves exchangeability when present. Fixing this law and
its weak gradient first gives the estimates for every admissible
reference solution and every $0<\sigma\le\sigma_N$.

For a test *u*, the [extra term](JabinWang/SkewVariation.lean) in the
separation argument is
```math
  \sum_{i=1}^N w_i\cdot A(x_i)\nabla_i u.
```
On the exponential trial $p=\exp(u/b(t))$ one has
$w_i=\nabla_i p=(p/b(t))\nabla_i u$. Each summand is zero pointwise.
The [symmetric construction](JabinWang/SkewFeasibility.lean) averages
the test before forming the exponential. The [weak equation](JabinWang/SkewExistence.lean)
then follows for the signed derivatives of the selected state.
No derivative of *A* is needed in this construction.

In the [prescribed-data example](Checks/SkewInitial.lean) the ordinary
speed has infinite expectation at time zero. Its short-time averages
diverge as the interval shrinks to zero, yet its spacetime integral
is finite. The same particles admit the estimates against the lacunary
reference in the presence of both interfaces and the line interaction.

#### Independence of the skew potential

[**`Skew.simultaneous`**](JabinWang/SkewInvariantEstimate.lean)
allows the particle equation and the reference equation to use different
bounded skew matrices. If their row divergences agree on periodic tests,
a single choice of traces satisfies the estimates for every such matrix.
This statement assumes finite initial entropy. No pointwise or almost
everywhere equality of the matrices is needed.

More generally suppose that $D=\mathrm{div}(A-A')$ is represented
by an integrable periodic field. Moving *D* into *F* preserves the
[reference equation](JabinWang/SkewReferenceInvariance.lean), and
preserves the [particle equation](JabinWang/SkewRegroup.lean) if
*D*(*x*<sub>*i*</sub>) is integrable against the particle law. A
[multiplier bound](JabinWang/SkewOrdinary.lean) on $\lVert D\rVert$
suffices to derive this integrability from finite initial entropy.
The [selected solution](JabinWang/SkewRepartition.lean) keeps the same
weak gradients and initial, interior and terminal traces.

The proof pushes the density times each component of the test gradient
and its weak partial derivatives to the torus. The resulting
[weighted integration by parts](JabinWang/SkewWeighted.lean) produces a
[Hessian contraction](JabinWang/SkewContraction.lean) that vanishes by
skew symmetry. The identity applies on the full configuration and on
the one-particle cell.

Two checks use the interface drift. The [first](Checks/SkewGauge.lean)
changes a matrix entry at every point. The [second](Checks/SkewTransfer.lean)
moves all but the mean of the unbounded ordinary shear into the
matrix term, leaving a constant ordinary field. For any *i* ≠ *j* and
integrable periodic profile *u*, the [centered shear](JabinWang/SkewShear.lean)
$`(u(x_j)-\int_0^1 u)\,e_i`$ has a skew potential whose entries are
bounded by $\int_0^1 |u|$.

#### Proposition 1 with a distributional velocity

[**`proposition1_skew`**](JabinWang/Proposition1Skew.lean)
gives the entropy solution and estimates (9) and (10) for a bounded
ordinary velocity plus the divergence of a bounded skew potential.
The ordinary velocity can again satisfy the weaker multiplier
hypothesis. At the zero matrix this gives an independent construction
of the solution in Proposition 1.

Both versions use the same proofs of the
[entropy and pair estimates](JabinWang/Proposition1.lean).
The [score estimate](JabinWang/Proposition1Nine.lean) follows from
dissipation on one prefix. A score budget controls the
[average over first labels](JabinWang/PairAverage.lean), and
[exchangeability](JabinWang/Proposition1Ten.lean) then gives the
individual bound, including when the interaction norm is zero.
[Moving a velocity component](JabinWang/SkewBounds.lean) between
the ordinary and matrix terms preserves both estimates.

In the [interface example](Checks/SkewBounds.lean), the initial density
is outside *L*<sup>2</sup> and has entropy at most $1-\log 2$. Both divergence
terms in (9) vanish. The negative norm of the interaction in (10)
is exactly 1/2, so each normalized test at an ordered pair has
product norm bounded by
```math
 \frac12\left(1+t+\frac{2(1-\log 2)}{N\sigma}\right).
```

#### Approximating a distributional velocity by bounded fields

[**`theorem1_skew_from_initial_of_form_bound`**](JabinWang/Theorem1SkewForm.lean)
allows the ordinary field *F* to satisfy the quadratic form estimate
on $|F|$ together with bounded divergence. For *d* > 2 this includes
$F\in L^{d/2,\infty}$. The distributional part $`\mathrm{div}\,A`$
can be the row divergence of any bounded skew matrix. One choice of
particle density and weak gradient satisfies (9), (10), all shifted
moment bounds and the comparisons with every positive first-order
reference. The [mixed trial](JabinWang/SkewShiftTrial.lean) has a
gradient parallel to the test gradient. The skew contribution vanishes
pointwise, so the [moment budget](JabinWang/MomentBalance.lean) and the
coefficient in the current estimate are unchanged.

[**`Skew.bounded_approximation`**](JabinWang/SkewBoundedApproximation.lean)
chooses solutions of the original particle problem with ordinary bounded
fields $`G_n+\mathrm{div}\,A_n`$. Their divergence is exactly the
prescribed *f*. The matrices can be [mollified](JabinWang/SkewMollification.lean)
independently of the ordinary field. The [weak limit](JabinWang/SkewWeakLimit.lean)
along any prescribed ultrafilter containing the tails records convergence
of the particle laws and weak gradients against bounded observables and
of each term in the equation against smooth moving tests. The two parts
of the external current converge separately. The proof uses the
[entropy and Fisher costs](JabinWang/GradientPairing.lean) to control
the product of the changing gradient and the matrix error when
*A*<sub>*n*</sub> → *A* in *L*<sup>1</sup> and $`\sup_n\|A_n\|_\infty<\infty`$.

For a [strip](JabinWang/SkewInterface.lean) the limiting drift charges
two parallel hyperplanes with opposite signs. For each real threshold
*K* the integral of $(|u_n|-K)_+$ has [lower limit at least
two](JabinWang/SkewInterfaceConcentration.lean) in the affected component
*u*<sub>*n*</sub>, even in the presence of an integrable background. Consequently
[every velocity moment of order greater than one diverges](JabinWang/SkewInterfaceNorm.lean).
The [four-dimensional example](Checks/SkewCritical.lean) combines these
layers with inverse-square shear, compression and a transverse interaction.
Its ordinary field lies outside weak *L*<sup>2</sup>.
#### Three norms for the weak gradients of growing marginals

[Fisher projection](JabinWang/Theorem1W1MarginalFisher.lean) requires
only the weak first derivatives, a positive lower bound and a bound on
the score. It applies to every injection of the *k* labels. If the
entropy and relative information are both $O(1/N)$, the [derivative
estimates](JabinWang/Theorem1W1SobolevRate.lean) give the following
[sufficient conditions](JabinWang/Theorem1W1Growing.lean).

| Error measured over time and all positions | Upper bound | Condition for convergence |
| --- | --- | --- |
| Largest individual derivative error in *L*<sup>1</sup> | $O(\sqrt{k/N})$ | *k*/*N* → 0 |
| Density error plus the *L*<sup>1</sup> norm of the Euclidean gradient error | $O(k/\sqrt N)$ | $k^2/N\to0$ |
| Density error plus the sum of the *k* derivative errors in *L*<sup>1</sup> | $O(k^{3/2}/\sqrt N)$ | $k^3/N\to0$ |

The [Euclidean estimate](JabinWang/EuclideanGradient.lean) takes the
norm in the product Hilbert space before integrating. The squared norm
of the relative score is the sum of the coordinate costs after weighting
by the density. This gives a factor $\sqrt{k}$ for the full gradient
and keeps the vacuum convention from Definition 2.

#### Sharpness for a nonconstant reference

The [two-mode example](Checks/TwoModesSharp.lean) realizes all three
thresholds with the same family of entropy solutions and with equal
diffusivities. The drift combines the singular shear and the
divergence-free line kernel. Both are tangent to the level sets of
the two heat profiles. For *T* > 0 the reference and the one-particle
factor of the product law are

```math
r_s(x)=1+w_0(s)\cos(2\pi x_2),\qquad
p_{a,s}(x)=r_s(x)+a\,w_1(s)\cos(8\pi x_2),\qquad
w_n(s)=\frac{e^{-(4^n 2\pi)^2s}}{4\cdot 8^n}.
```

The [normalized initial relative entropy](Checks/TwoModesEntropy.lean)
is at most *a*<sup>2</sup>. The proof applies to any weak gradient from
Definition 2. For 0 < *a* ≤ 1 and 1 ≤ *k* ≤ *N*, put
$`L=C_T\min(\sqrt{k}\,a,1)`$, with $C_T=T\pi w_0(T) w_1(T)/8>0$.
The [three lower bounds](Checks/TwoModesBounds.lean) in the order of
the table above are *L*, $`\sqrt{k}\,L`$ and *kL*.

- [Averaging with a translation](Checks/TwoModesProjection.lean)
  by half a period removes the first mode and preserves the second.
  The [scalar comparison for all weights](JabinWang/TensorComparison.lean)
  passes to arbitrary products. Reducing the amplitude to the smaller
  of its value and $1/\sqrt{k}$ extends the
  [product lower bound](JabinWang/TensorTiltLower.lean) to every scale.
- [Testing one derivative](Checks/TwoModesDerivative.lean) against
  the first sine mode leaves the distance of the two product laws
  on the other *k*−1 labels. The second mode handles *k* = 1.
  Cauchy–Schwarz over the labels gives the Euclidean lower bound
  with the norm taken before integration.

For $a_N=N^{-1/2}$, each sufficient condition in the table is also
necessary for convergence in this example. More generally, for
$N^{-1/2}\le a_N\le1$, the [exact criterion](Checks/TwoModesFamily.lean)
is $k_N^j a_N^2\to0$ for $j=1,2,3$, respectively. These are worst-case
thresholds. Special reference solutions can give faster convergence.

#### Marginal orders chosen from the actual errors

[The weighted estimates](JabinWang/Theorem1W1GradientLimit.lean) allow
arbitrary initial rates. Write $H_N^0$ for the initial normalized
relative entropy and set $j=1,2,3$ in the order of the rows above.
For eventually positive orders *k*<sub>*N*</sub>, the three
[scale conditions](JabinWang/MarginalScale.lean) are

```math
\frac{k_N^j}{N}\to0,\qquad
k_N^j H_N^0\to0,\qquad
k_N^j(\sigma-\tau_N)^2\to0 .
```

The initial condition uses extended real numbers, so it ensures finite
initial entropy for large *N*. The last condition implies
*τ*<sub>*N*</sub> → *σ*. The [weighted Fisher limit](JabinWang/Theorem1W1Weighted.lean)
holds uniformly on the closed time interval, without exchangeability.
For marginal convergence it suffices to have exchangeability for all
sufficiently large *N*.

#### Observation of the full configuration

When *K* = 0 the [first-order gradient bound](JabinWang/Theorem1W1Noninteracting.lean)
contains no 1/*N* term. The proof retains the shifted entropy estimate
until the finite particle correction cancels. The
[convergence theorem](JabinWang/Theorem1W1NoninteractingLimit.lean)
only needs the initial and diffusivity conditions in the preceding
display. The gradients can be taken from any other weak equation
solved by the same density, by [uniqueness](JabinWang/GradientErrors.lean)
of the spatial weak derivatives after projection.

The two-mode density also satisfies the equation without interaction.
Its [initial entropy](Checks/TwoModesFree.lean) satisfies
$a_N^2/8192\le H_N^0\le a_N^2$. For any $0\le a_N\le1$ and eventually
$1\le k_N\le N$, each of the three gradient errors tends to zero
[if and only if](Checks/TwoModesAll.lean) $k_N^j H_N^0\to0$,
or equivalently $k_N^j a_N^2\to0$. This includes perturbations smaller
than *N*<sup>−1/2</sup> and amplitudes that vanish on a subsequence.

In the [full configuration example](Checks/TwoModesFull.lean), let
*k*<sub>*N*</sub> = *N* and $a_N=N^{-p/2}$ for a natural number *p*. The three
thresholds are exactly *p* > 1, *p* > 2 and *p* > 3, respectively. They
apply to the same solution with the singular shear and line kernel.

#### Prescribed correlated initial laws

[Proposition 1 for a family](JabinWang/InitialLaws.lean) chooses
the density and weak gradient for every *N* before a reference is
specified. For a positive *W*<sup>1, ∞</sup> reference the
[construction from initial data](JabinWang/Theorem1W1Initial.lean)
accepts arbitrary normalized nonnegative densities *p*<sub>*N*</sub> with finite
relative entropy. The choice of solutions uses a bounded external
field, as in Proposition 1. The comparison of existing solutions
continues to require only bounded divergence and the weak equations.

The [entropy and empirical risk limits](JabinWang/Theorem1W1InitialLimit.lean)
hold without symmetry. Eventual symmetry of *p*<sub>*N*</sub> suffices for convergence
of fixed marginals uniformly on the closed interval. The
[weighted Fisher and gradient estimates](JabinWang/Theorem1W1InitialGradient.lean)
use the prescribed *p*<sub>*N*</sub> in the initial entropy. They keep the weak
gradients from the construction. An [eventual rate bound](JabinWang/MarginalScaleRate.lean)
on the entropy and squared diffusivity error implies the corresponding
weighted conditions.

The [correlated example](Checks/CorrelatedLimit.lean) imposes a parity
constraint on the product of the initial density of the lacunary heat
flow below. A spin is 1 on the first horizontal half of the cell
and −1 on the other half. Since the reference depends only on the
vertical coordinate, this spin has mean zero under the initial law.
Multiplying the joint density by $1+\prod_i\mathrm{spin}(x_i)$
preserves [every proper marginal](Checks/ConstrainedCost.lean).
Yet the full joint density vanishes on half the configuration space
and its *L*<sup>1</sup> distance from the independent product is exactly one.
The normalized relative entropy is $(\log 2)/N$. For the singular line
kernel and zero external field the constructed laws converge in the
summed Sobolev norm whenever $k_N^3/N\to0$.

#### An example outside the second-order hypothesis

The [first-order chaos example](Examples/FirstOrderChaos.lean) on the
two-dimensional unit torus uses the heat flow

```math
r_\sigma(t,x,y)=1+\frac14\sum_{n\ge0}8^{-n}
   e^{-\sigma(2\pi\,4^n)^2 t}\cos(2\pi\,4^n y).
```

The density lies between 1/2 and 3/2, with spatial Lipschitz
constant at most *π*. No almost everywhere equal version has a
uniform *W*<sup>2, *p*</sup> bound for any *p* ≥ 1. Testing the second derivative
against the *n*-th cosine would bound $\pi^2 2^n/2$ uniformly as
*t* ↓ 0. A singular line interaction and an unbounded shear
outside *L*<sup>2</sup> both act tangentially to the level sets.

The *N*-particle solution is the product of the first *N* modes with
diffusivity $\tau_N=1+(-1)^N/(2\sqrt N)$ for *N* ≥ 1. Its initial
per-particle entropy is at most $8/(49\cdot64^N)$. The mismatch
has magnitude $1/(2\sqrt N)$ and square $1/(4N)$. Lean checks
the joint weak equation, entropy dissipation, the quantitative bounds
and convergence for every sequence of marginal orders $k_N=o(N)$.

The [gradient example](Examples/FirstOrderGradients.lean) applies all
three bounds to these same particle laws. A [second sequence](Examples/GrowingGradients.lean)
keeps only $m=\lfloor\log_{4096} N\rfloor$ modes and takes
$\tau_N=1+8^{-m}$. The [first omitted cosine](Checks/LacunaryOmitted.lean)
gives the lower bound in

```math
\frac{1}{128\cdot64^m}\le H_N^0\le\frac{8}{49\cdot64^m},
\qquad (\sigma-\tau_N)^2=64^{-m},\qquad \sigma=1.
```

Both errors have order *N*<sup>−1/2</sup>. The choice *k*<sub>*N*</sub> = 2<sup>*m*</sup> tends to
infinity and satisfies $k_N^3/64^m=8^{-m}\to0$.
Lean verifies all three gradient limits, the uniform marginal limit
and the uniform decay of $k_N^3 I_N$.

### Quadratic diffusivity error

The next estimate strengthens the viscosity dependence in Theorem 1.
It is a separate result in this project. The paper's displayed estimate
is still available with its original hypotheses.

[`theorem1_quadratic`](JabinWang/Theorem1Quadratic.lean) uses the same
solution concepts and kernel hypotheses. It requires *σ*<sub>*N*</sub> > 0.
No ordering of the two diffusivities is used. Put
$`G=\|r\|_{L^\infty_t W^{1,\infty}_x}`$ using the maximum of the
componentwise essential bounds, $L=dG/c$ for the lower bound *r* ≥ *c* > 0,
and choose any $0<\theta\le\sigma_N$. For the same representatives
and all $s\in[0,T]$ the theorem gives

```math
H_N(s)+\frac1N\le e^{A s}
\left(H_N(0)+\frac1N+\frac{(\sigma-\sigma_N)^2}{2\sigma_N}L^2s\right).
```

Here $A=J(4k+16k^2)$, where
*J* = [`FirstOrder.cost`](JabinWang/FirstOrderReduction.lean)
evaluated at *d*, *θ*/2 and *G*/*c*. The coefficient uses neither
the initial entropy nor the norm of the external divergence. The proof
still uses the bounded divergence hypothesis to justify testing.
[`theorem1_quadratic_uniform`](JabinWang/Theorem1Quadratic.lean)
selects the reference before any particle law or diffusivity is supplied.

The [diffusion calculation](JabinWang/QuadraticDiffusion.lean) uses
$u=\nabla_X\log\rho_N$ and $v=\nabla_X\log r^{\otimes N}$. The weak
integration by parts in (30) turns the diffusion term into the integral
against the particle law of

```math
-\sigma_N|u-v|^2+(\sigma-\sigma_N)(u-v)\cdot v
\le -\frac{\sigma_N}{2}|u-v|^2+
\frac{(\sigma-\sigma_N)^2}{2\sigma_N}|v|^2.
```

The [same logarithmic tests](JabinWang/MaterialEstimate.lean) supply
the weak identities for both estimates. [The interaction bound](JabinWang/QuadraticSlab.lean)
spends *θ*/2 of the relative Fisher information.
[Time integration](JabinWang/QuadraticEvolution.lean) retains the shift on
the left. [Closing the estimate](JabinWang/QuadraticTraces.lean) and
[passing to extended KL](JabinWang/QuadraticKL.lean) also cover an
exceptional terminal time and infinite initial entropy.

For *K* = 0 the shift cancels. At equal diffusivities this gives
$H_N(s)\le H_N(0)$. [`theorem1_product`](JabinWang/Noninteracting.lean)
then gives exact preservation of product initial data at every time
for the selected laws, without a symmetry assumption.

Under $H_N(0)\le H/N$ and $(\sigma-\sigma_N)^2\le S/N$, the
[rate](JabinWang/QuadraticRate.lean) is $H_N(s)\le C/N$ with

```math
C=e^{AT}\left(H+1+\frac{S}{2\theta}L^2T\right)-1.
```

[`corollary1_quadratic_rate`](JabinWang/QuadraticChaos.lean) gives (13)
for exchangeable laws under this weaker error requirement.
[`corollary1_quadratic`](JabinWang/QuadraticChaos.lean) allows
$\sigma_N\to\sigma>0$ from either side. The [test sequence](Checks/BelowDiffusion.lean)
$\sigma_N=1-1/(2\sqrt N)$ lies below one for every *N* ≥ 1.
Its error eventually exceeds *B*/*N* for each fixed *B*. The
[singular shear test](Checks/QuadraticShear.lean) uses the line
distribution with this sequence and two different reference densities.

#### Retaining the relative Fisher information

[**`theorem1_fisher`**](JabinWang/Theorem1Fisher.lean) strengthens
the quadratic estimate. Use *u*, *v* as in the diffusion calculation,
let *D* be the [defect in (8)](#strong-attainment-of-the-initial-law),
and put
```math
\mathcal F_N(s)=\frac1N\int_0^s\!\int\rho_N |u-v|^2,\qquad
\alpha=\begin{cases}
\sigma_N&\sigma=\sigma_N,\\[2pt]
\sigma_N/2&\sigma\ne\sigma_N.
\end{cases}
```
The same right hand side now bounds
```math
H_N(s)+\frac1N+\frac{D(s)}N+
\left(\alpha-\frac\theta2\right)\mathcal F_N(s).
```
The [closed identity](JabinWang/ClosedScoreEvolution.lean) precedes
Young's inequality. It retains the signed viscosity term and the exact
difference in (8). The [Grönwall step](JabinWang/FisherGronwall.lean)
uses only the almost everywhere spatial estimate. The
[Fisher integral](JabinWang/FisherVersion.lean) is absolutely
continuous and uses the input densities. Its value is
[independent of the witness](JabinWang/IntrinsicFisher.lean) of
the distributional gradient, by
[uniqueness on finite Fisher slabs](JabinWang/GradientUniqueness.lean).

[**`corollary1_fisher`**](JabinWang/FisherChaos.lean) proves uniform
convergence of $\mathcal F_N$ to zero when $H_N(0)\to 0$ and
$\sigma_N\to\sigma>0$. No symmetry is required. With
$H_N(0)\le H/N$, $(\sigma-\sigma_N)^2\le S/N$ and $\sigma_N\ge\theta>0$,
[`corollary1_fisher_rate`](JabinWang/FisherChaos.lean) gives
$\mathcal F_N(s)\le 4 C/(\theta N)$ with *C* as above, evaluating
the growth exponent at *θ*/2 and keeping 2*θ* in the
viscosity denominator.

At zero interaction norm one can
[let the spatial coefficient tend to zero](JabinWang/FisherZero.lean).
For equal diffusivities this leaves the full *σ*<sub>*N*</sub> in front
of $\mathcal F_N$. Product initial data then give
[zero defect and equality of the scores](JabinWang/FisherRigidity.lean).
The [heat tensor check](Checks/FisherHeat.lean) also treats unequal
diffusivities in an unbounded shear.

#### Spatial weak derivatives of marginals

The following are consequences of the dissipative estimate beyond
the density convergence in Corollary 1. For an ordered selection *a*
of *k* distinct labels write *p*<sub>*a*</sub> for the marginal and $R_k=r^{\otimes k}$.
[**`theorem1_marginal_fisher`**](JabinWang/Theorem1MarginalFisher.lean)
starts with finite initial relative entropy. It obtains the distributional
derivatives of *p*<sub>*a*</sub> by [integrating those of the joint density](JabinWang/MarginalGradient.lean).
The [tensor derivative](JabinWang/TensorGradient.lean) is
$R_k\nabla\log r(x_i)$ on each observed coordinate. Both constructions
apply directly to the almost everywhere data of the weak equations.

For each coordinate, averaging over the omitted labels decreases the
[relative Fisher cost](JabinWang/FisherProjection.lean). The proof
subtracts the [variance of the conditional score](JabinWang/FisherBarycenter.lean)
and handles zero density explicitly. For exchangeable laws, every
selection satisfies $\mathcal F_k(p_a;s)\le\mathcal F_N(s)$ at once
for 0 ≤ *s* ≤ *t*, with both sides normalized per particle. The
[permutation argument](JabinWang/MarginalFisher.lean) uses uniqueness
of weak gradients, so no symmetry of the chosen witness is assumed.

Let *B*<sub>*k*</sub> bound the essential supremum in time of the marginal *L*<sup>1</sup>
error over all *a*, and let $L=dG/c$ bound the reference score.
Set $E_a=p_a-R_k$ and integrate the norms below in space and time.
The [derivative estimate](JabinWang/GradientError.lean) and
[sum over observed labels](JabinWang/MarginalSobolev.lean) give
```math
\begin{aligned}
\sup_{a,i}\|\nabla_i E_a\|_1 &\le \sqrt{t\mathcal F_N(t)}+t B_k L,\\[2pt]
\sup_a\bigl(\|E_a\|_1+\textstyle\sum_i\|\nabla_i E_a\|_1\bigr)
&\le t B_k+k\bigl(\sqrt{t\mathcal F_N(t)}+t B_k L\bigr).
\end{aligned}
```
[`corollary1_sobolev`](JabinWang/SobolevChaos.lean) gives convergence
in $L^1_t W^{1,1}_x$ for fixed *k* and uniform convergence of the
normalized Fisher integrals over all orders and all time prefixes.
In the [rate estimate](JabinWang/SobolevChaosRate.lean) substitute
$B_k=\sqrt{2kC/N}$ from the quadratic entropy bound and the $O(1/N)$
bound on $\mathcal F_N$ above. For
[growing orders](JabinWang/GrowingSobolev.lean), *k*/*N* → 0 suffices
for the largest single derivative and $k^3/N\to0$ suffices for the sum.

At [uniform reference density](JabinWang/UniformGradient.lean) the score
vanishes. This removes the *tB*<sub>*k*</sub>*L* term, giving
[an upper bound](JabinWang/UniformSobolevRate.lean) of order $k/\sqrt N$
for the summed norm. In the [biased heat example](Checks/SharpGradientRate.lean),
a [sine test](Checks/SharpGradientTest.lean) bounds each derivative
from below by $t\pi e^{-4\pi^2t}/(2\sqrt N)$ for every 1 ≤ *k* ≤ *N*.
Thus in this family the summed norm tends to zero
[if and only if](Checks/SharpSobolev.lean) $k^2/N\to0$. All constants
are independent of the choice of distributional gradient in Definition 2.

#### Sharpness of the quadratic error

The [moving particle example](Checks/HeatTensors.lean) takes *K* = 0
and the [unbounded shear](Checks/Drift/Shear.lean) outside *L*<sup>2</sup>.
Both laws start at the same nonconstant product. The particle and
reference marginals at time *s* are *p*<sub>*τ*</sub> and *p*<sub>*σ*</sub>, where

```math
p_\tau(s,x)=1+a_\tau(s)\cos(2\pi x_2),\qquad
a_\tau(s)=\tfrac12 e^{-4\pi^2 \tau s}.
```

The [product rule](Checks/MovingProduct.lean) and
[coordinate projections](Checks/TensorSolution.lean) lift the strong
one-particle equation, valid almost everywhere, to the joint equation.
[Testing the weak divergence](Checks/JointField.lean) gives the drift
in (6). The [logarithmic test](Checks/MovingLog.lean) and
[time integration](Checks/MovingDissipation.lean) prove equality in
(8) for every time, including both endpoints.

For *N* ≥ 1, [`particleKL_tensor`](JabinWang/TensorKL.lean)
identifies the normalized entropy of two tensor powers with the
one-particle entropy. This also holds for infinite entropy, by
[freezing the other coordinates](JabinWang/TensorIntegral.lean).
The [cosine observation](Checks/HeatObservation.lean) has mean
$a_\tau(s)/2$ under *p*<sub>*τ*</sub>(*s*). For $0<\tau,\sigma\le M$ the
[observation bound](JabinWang/TensorObservation.lean) and the
quadratic estimate give

```math
\frac{1}{2}\left(\frac{4\pi^2 s\,a_M(s)}{2}\right)^2(\sigma-\tau)^2
\le H_N(s)\le \frac{L^2 s}{2\tau}(\sigma-\tau)^2.
```

In particular, [`heatParticles_rate`](Checks/HeatRate.lean) sets
*σ* = 1 and $\tau=1\pm1/(2\sqrt N)$. At every fixed *s* > 0
the entropy lies between positive multiples of 1/*N*, even though
$H_N(0)=0$. The plus sign satisfies the ordering in Theorem 1.
The same particles solve (6) and (8) with the
[nonzero singular line interaction](Checks/DiffusionLine.lean), which
is tangent to the heat profiles.

#### Critical marginal orders from diffusion alone

In [`sharp_example`](Checks/DiffusionSharp.lean) the initial law is
exactly the reference product. Take any sequence *τ*<sub>*N*</sub> > 0 and fix
*σ*, *T* > 0. For every $1\le k=k_N\le N$, the following conditions are
necessary and sufficient for convergence to zero.

| Error | Condition |
| --- | --- |
| Marginal *L*<sup>1</sup> at any fixed positive time, or uniformly in time | $k(\sigma-\tau_N)^2\to0$ |
| Largest single gradient in space-time *L*<sup>1</sup> | $k(\sigma-\tau_N)^2\to0$ |
| Space-time *L*<sup>1</sup> with the Euclidean norm on all gradients | $k^2(\sigma-\tau_N)^2\to0$ |
| Space-time *L*<sup>1</sup> with the sum of the gradient norms | $k^3(\sigma-\tau_N)^2\to0$ |

The [three gradient criteria](Checks/DiffusionCriteria.lean) use the
same weak gradient for every reference diffusivity and every order.
For the lower bounds a [sine test](Checks/DiffusionTest.lean) on the
differentiated coordinate leaves a
[weighted difference of products](JabinWang/WeightedDistance.lean)
on the other coordinates. A [bounded observation](JabinWang/TensorStatistic.lean)
separates these products, and the [time integral](Checks/DiffusionSlab.lean)
uses $[T/2,T]$. At $\tau_N=1\pm1/(2\sqrt N)$ with *σ* = 1 the
[critical orders](Checks/DiffusionRate.lean) are *o*(*N*), $o(\sqrt N)$
and $o(N^{1/3})$ for the respective gradient norms. The sign can be
chosen separately at each *N*.

The [density criterion](Checks/DiffusionFixed.lean) also holds at
*σ* = 0. More generally, let *T* > 0 and *σ*, *τ* ≥ 0 all vary
with *N*. Define
```math
\lambda=4\pi^2,\qquad
w=\frac{T}{1+\lambda T\max(\sigma,\tau)},\qquad
D=\min\{\sqrt k\,\lambda w|\sigma-\tau|,1\}.
```
The essential supremum and the closed-interval supremum of the
marginal *L*<sup>1</sup> error [both lie between](Checks/DiffusionMarginal.lean)
$e^{-1}D/32$ and 3*D*.
The [time](Checks/DiffusionWindow.lean) *w* detects the difference
before the faster mode decays below *e*<sup>−1</sup> of its initial amplitude.
The [moving interval criterion](Checks/DiffusionMoving.lean) is
$k(\lambda w|\sigma-\tau|)^2\to0$. On a single moving time slice *s*
the corresponding criterion is $k(a_\tau(s)-a_\sigma(s))^2\to0$.
Both estimates use a [two-sided comparison](JabinWang/TensorTiltDistance.lean)
for products of two different perturbations of a common base law.

### Tests on the closed interval

The result [`JabinWang.theorem1`](JabinWang/Theorem1Particle.lean) takes
[the reference flux equation (2)](JabinWang/SpaceTimeFlux.lean) and
[the particle equation (6)](JabinWang/SpaceTimeParticle.lean) with
smooth space-time tests on the torus. The particle solution uses the
original field, the kernel and its divergence. Its definition is
independent of the reference solution and the potential decomposition.

For *N* ≥ 1, *T* > 0, a positive lower
bound *c* on the reference density and $\sigma_N\ge\sigma>0$, the
estimate holds for the given densities at almost every time. The proof
also selects representatives on [0, *T*]. The following properties
are proved during the construction.

- The reference $v(t,x)$ is jointly continuous, uniformly Lipschitz in
  space and equal to *r* almost everywhere. It agrees with the initial
  density almost everywhere in space. Unit mass, periodicity and the
  positive lower bound hold throughout the interval.
- The particle density $q(t,X)$ is jointly measurable and weakly continuous
  in *L*<sup>1</sup>. It preserves the initial law and agrees with *ρ*<sub>*N*</sub> at almost
  every time. It satisfies the same equation on joint tests.
- The entropy of *q* relative to $v^{\otimes N}$ is finite and lower
  semicontinuous on [0, *T*]. The estimate holds at **every** time,
  including *T*. Its right side uses the original initial densities.

[`TorusReference`](JabinWang/TorusRegularity.lean) uses a separate
$L^\infty_t W^{2,p}_x$ bound for each finite *p* ≥ 1. The witnesses
and the exceptional time sets can depend on *p*.
[`theorem1_of_exponent`](JabinWang/Theorem1Particle.lean) shows that
$p=2(d+1)$ alone suffices. [`theorem1_continuous`](JabinWang/Theorem1Traces.lean)
gives the pointwise bound for the supplied densities when *r* is continuous
and the joint law is already continuous against smooth periodic tests.

Write *G* for the essential maximum of the reference density and its
first partials in absolute value, *g* = *G*/*c*, and *E*<sub>0</sub> for the initial
entropy per particle relative to cell volume. Take
$`D=\|\mathrm{div}\,F\|_\infty`$ if the diffusivities differ and
*D* = 0 if they agree. The [coefficient](JabinWang/PowerDivergence.lean)
in the displayed estimate is

```math
M=16\max\left\{
\frac{2 E_0}{\sigma}+2d^2 g^2+\frac{d^2}{\sigma^2}+\frac{2D}{\sigma},
\quad
\frac{16e^2}{\sigma}(d^3g^2+d)+48e^2d^2g^2
\right\}.
```

The factor 16 comes from the choice of bounded potentials. The
constant is independent of the higher Sobolev norms and is uniform
in *N* when the input bounds are uniform. The
[checks](Checks/FirstOrder.lean) cover a single exponent, the
equal-diffusivity simplification in Remark 2 and the endpoint estimate
for an unbounded shear.

### Uniformity in the particle count

[`theorem1_uniform`](JabinWang/Theorem1Uniform.lean) selects the
continuous reference once for all particle counts, initial laws and
particle diffusivities. The joint traces satisfy (8) and the entropy
estimate on the whole interval. The [same traces](JabinWang/UniformEstimate.lean)
work for all common bounds on the inputs.

The [comparison of initial entropies](JabinWang/UniformCoefficient.lean)
gives $E_0\le H_N(0)+\log\max(1,G)$ at finite initial entropy. It
uses the essential first-order size on the time interval to bound the
initial trace. Thus if $H_N(0)\le H$, one can take the same *M* in
Theorem 1 for every *N* by substituting $H+\log\max(1,G)$ for *E*<sub>0</sub>.
The right side retains the actual *H*<sub>*N*</sub>(0) and $|\sigma-\sigma_N|$.

[`UniformTheorem1.family`](JabinWang/EntropyFamily.lean) applies this
to a sequence of entropy solutions. The entropy conclusion of Corollary 1
follows without a symmetry assumption.

- `EntropyFamily.tendsto` proves uniform convergence of the selected
  entropies to zero on [0, *T*] if $H_N(0)\to 0$ and *σ*<sub>*N*</sub> → *σ*.
  For the given densities the conclusion uses the essential supremum in
  time. Initial relative entropy may be infinite at finitely many indices.
- `EntropyFamily.rate` proves the [explicit bound](JabinWang/EntropyRate.lean)
  below when $H_N(0)\le H/N$ and $|\sigma-\sigma_N|\le S/N$.

```math
\sup_{0\le s\le T} H_N(s)
\le \frac{e^{M(k+k^2)T}}{N}
  \left(H+1+M(1+T(1+k^2))S\right).
```

The [repulsive cosine example](Checks/RepulsiveFamily.lean) checks
both conclusions on correlated Gibbs laws. The negative cosine potential
makes the [energy](Checks/RepulsiveCosine.lean) nonpositive. Its mean
under the uniform product law is −1, from the diagonal alone. The
[partition function](Checks/GibbsEntropy.lean) is at least *e*<sup>−1</sup> by
Jensen's inequality. Thus $0<H_N(0)\le 1/N$ for every *N* ≥ 2.

### Corollary 1 and finite marginals

[`corollary1`](JabinWang/Corollary1.lean) takes the same two equations
and Definition 2 at each particle count. It proves convergence of the
entropies when $H_N(0)\to0$ and $\sigma_N\to\sigma>0$. If the laws are
exchangeable at almost every time, it also proves strong convergence
of the marginals at each fixed order *m* ≥ 1. Under the two rate
hypotheses above, `corollary1_rate` gives (13) with the explicit
constant *C* in the entropy bound *C*/*N*.

```math
\mathrm{ess}\,\sup_{0\le s\le T}\;
\max_{a:\{1,\ldots,m\}\hookrightarrow\{1,\ldots,N\}}
\|\rho_{N,a}(s)-r(s)^{\otimes m}\|_{L^1}
\le \frac{\sqrt{2mC}}{\sqrt N}.
```

Here *a* is any ordered selection of distinct labels.
[Formula (7)](JabinWang/MarginalDensity.lean) integrates out the other
coordinates. The [proof of (12)](JabinWang/MarginalKL.lean) uses all
*N* [cyclic translates](JabinWang/CyclicCover.lean) of a selection.
Each label occurs *m* times. Applying [Finner's inequality](JabinWang/Finner.lean)
to these overlapping sets and using [bounded tests](JabinWang/ParticleDual.lean)
gives *H*<sub>*m*</sub> ≤ *H*<sub>*N*</sub> even when *m* does not divide *N*.
[Pinsker's inequality](JabinWang/ParticlePinsker.lean) then gives
the squared *L*<sup>1</sup> error bound 2*mH*<sub>*m*</sub>. The [time argument](JabinWang/StrongChaos.lean)
works with the original density versions.

The individual marginal inequality holds already under cyclic symmetry.
For general laws the proof controls the [cyclic average](JabinWang/CyclicMarginal.lean)
of the marginal densities. The [labeled counterexample](Checks/LabelSymmetry.lean)
shows the issue with dropping symmetry in (12). Biasing just one
particle gives joint entropy per particle 2/*N* and entropy 2 for
that particle alone. The [Gibbs example](Checks/GibbsChaos.lean)
checks the rate with correlations. The [line distribution example](Checks/SingularChaos.lean)
checks both conclusions with $\sigma_N=\sigma+1/N$.

### Sampling labels without a symmetry hypothesis

[**`corollary1_mean`**](JabinWang/MeanChaos.lean) controls the root mean
square over ordered injections *a* chosen uniformly without replacement.
For each fixed *k* > 0 this error tends to zero uniformly on the closed
interval for the selected representatives and in essential supremum
for the original solutions. The average over labels is taken first.

```math
\frac{1}{\# A}\sum_{a\in A} H_k(\rho_{N,a}\mid r^{\otimes k})\le H_N,
\qquad
\left(\frac{1}{\# A}\sum_{a\in A}
\|\rho_{N,a}-r^{\otimes k}\|_1^2\right)^{1/2}\le\sqrt{2kH_N}.
```

The [finite inequalities](JabinWang/MeanMarginal.lean) hold for any
family *A* in which each particle appears the same positive number
of times. The proof uses [a separate test for each marginal](JabinWang/CoverTests.lean)
to bound the mean of the entropies. [The time argument](JabinWang/CoverInterval.lean)
uses simultaneous attainment of the limiting test values.
`InitialFamily.rms_growing` allows varying orders under the weighted
initial entropy and viscosity hypotheses. In the [exceptional pair example](Checks/LabelMean.lean),
one specified pair stays at distance at least 2/5 while the root
mean square at order *k* stays below $\sqrt{2k/N}$.

### The same representatives for both estimates and all marginals

[**`theorem1_simultaneous`**](JabinWang/Simultaneous.lean) chooses one
continuous reference for all particle counts and positive particle
diffusivities. Each selected joint density satisfies (8) on the closed
interval, the quadratic estimate, and the original estimate whenever
*σ*<sub>*N*</sub> ≥ *σ*. The weak gradient is shared with the supplied law.
For a sequence of systems use [`theorem1_family`](JabinWang/SelectedFamily.lean).

The order of selection can also be reversed.
[**`theorem1_all_references`**](JabinWang/AllReferences.lean) takes a
particle solution with finite initial entropy. It chooses the joint
law before any reference density, its lower bound or its diffusivity
is supplied. The same joint law then satisfies both estimates and
both supremum identities for every admissible comparison. For the
original inequality the comparison diffusivity must be at most
*σ*<sub>*N*</sub>. The proof [passes continuous upper bounds to one cluster
of the joint laws](JabinWang/ClusterKL.lean). It does not intersect
uncountably many full-measure sets of times. A [check with all positive
heat diffusivities](Checks/AllHeatReferences.lean) uses one correction of
a biased terminal slice and a nonzero singular interaction.

With finite initial relative entropy, the [entropy supremum](JabinWang/TraceSupremum.lean)
and the [marginal error supremum](JabinWang/TraceMarginal.lean) of these
representatives on [0, *T*] equal the corresponding essential suprema
of the supplied laws. Neither equality requires symmetry. For the
marginal error, choose the sign of the difference at a target time,
then pass to that time with this fixed bounded test. This also works
for a terminal cluster. [Exchangeability](JabinWang/TraceSymmetry.lean)
almost everywhere in time passes to every selected slice. Thus
`SelectedFamily.marginalKL` gives (12) at both endpoints as well.

[`corollary1_closed` and `corollary1_closed_rate`](JabinWang/ClosedChaos.lean)
give convergence and (13) with ordinary time suprema for these
representatives. The [terminal label example](Checks/TerminalLabels.lean)
explains the role of this selection. It uses the singular line kernel,
uniform initial data and equal diffusivities. Changing a single label
at the last time keeps every law normalized and preserves both
Definition 2 and almost everywhere exchangeability. The assigned
one-particle error stays bounded away from zero uniformly in *N*.
The selected laws are exchangeable at every time and have zero
marginal error at every order.

### Growing marginals and sharpness in Remark 4

Under the rate hypotheses of Corollary 1, [`corollary1_growing`](JabinWang/GrowingMarginals.lean)
allows any eventually positive order $m_N=o(N)$. The error above tends
to zero uniformly over the label selections. The same conclusion holds
under the quadratic diffusivity condition with a common positive lower
bound on *σ*<sub>*N*</sub>.

[An explicit family](Checks/SharpChaos.lean) attains the order of (13).
The reference is uniform, both diffusivities are one, and the particles
are independent with one-particle density
$1+e^{-4\pi^2s}\cos(2\pi x_2)/(2\sqrt N)$.
The [equations and entropy inequality](Checks/SharpSolution.lean)
hold with the singular line kernel and the unbounded shear field.
The initial entropy per particle is at most $1/(8N)$. For *T* > 0 and
1 ≤ *m* ≤ *N*, [`essential_distance`](Checks/SharpDistance.lean) gives

```math
\frac{1}{8}\sqrt{\frac{m}{N}}
\le \mathrm{ess}\,\sup_{0\le s\le T}
\max_a\|\rho_{N,a}(s)-1\|_{L^1}
\le \frac{1}{2}\sqrt{\frac{m}{N}}.
```

The [lower bound](JabinWang/TensorLower.lean) tests the product
density against a sum of centered modes and controls its
[fourth moment](JabinWang/TensorMoment.lean). Continuity at the initial
time gives the lower bound for the essential supremum. For this one
family, `order_iff` proves convergence exactly when $m_N/N\to 0$.
This demonstrates worst-case sharpness under the permitted initial bias.

#### Growing marginals with zero initial error

[`product_order`](Checks/RepulsionSharp.lean) proves that the same
condition *k*/*N* → 0 is necessary in general even for exactly matched
product data and identical positive diffusivities. The
[repulsive interaction](#why-the-finite-particle-term-is-necessary)
and the particle solutions are chosen before the marginal orders and
observation times. At **each fixed positive time**, convergence of the
largest *L*<sup>1</sup> error over all choices of *k* labels is equivalent to
*k*/*N* → 0. The [same equivalence](Checks/RepulsionChaos.lean) holds
for the supremum on [0, *T*] and the essential supremum.

Write *U*<sub>*k*</sub> for the centered pair potential on the observed labels.
For every choice of 1 ≤ *k* ≤ *N* with *N* ≥ 2,
[exchangeability](JabinWang/ExchangeablePair.lean) gives the exact
[projection identity](Checks/RepulsionProjection.lean)
```math
\mathbb E_{P_{s,k}} U_k=\frac{k-1}{N-1}\mathbb E_{P_s}U_N.
```
The diagonal contributes nothing to the centered expectation.
Applying the [one-sided variation bound](JabinWang/VariationDeficit.lean)
to 1−*U*<sub>*k*</sub> and using Pinsker for the upper bound gives
```math
4c_\sigma\min(s,1)^2\left(\frac{k-1}{N}\right)^2
\le \|p_{s,k}-1\|_1
\le \min(s,1)\sqrt{2C_\sigma k/N}.
```
These [bounds](Checks/RepulsionMarginal.lean) determine the convergence
threshold. For moving times *s*<sub>*N*</sub> the exact condition is
$(k/N)\min(s_N,1)^2\to0$. In particular the full joint error converges
to zero when *s*<sub>*N*</sub> → 0.

#### Higher order cancellation in square-integrable densities

The following projection estimate is an extension of the marginal
analysis. Let *p* be an exchangeable square-integrable density relative
to a product probability $\mu^{\otimes N}$. Suppose every marginal of
order strictly below *r* has density one. For any list of *k* distinct
labels, [`marginal_square`](JabinWang/MarginalSquare.lean) gives
```math
\binom{N}{r}\int (p_k-1)^2\,d\mu^{\otimes k}
\le \binom{k}{r}\int (p-1)^2\,d\mu^{\otimes N}.
```
The proof [resamples the unobserved labels](JabinWang/Resample.lean).
The [gain in squared norm](JabinWang/ProjectionEnergy.lean) from adding
one observation is itself a squared projection norm. By induction the
[sum of the losses](JabinWang/ProjectionOrder.lean) from deleting one
observed label at a time is at least *r* times the current squared
norm. [Exchangeability](JabinWang/ExchangeableProjection.lean) makes
these losses equal. [Identifying the projection with (7)](JabinWang/ProjectionMarginal.lean)
then gives the stated binomial factor.

In particular, if the one-particle law is exactly *μ* and
$`\|p-1\|_2\le A`$, [`marginal_rates`](JabinWang/MarginalSquareRate.lean)
bounds the marginal *L*<sup>1</sup> error by *Ak*/*N* and the **unnormalized**
relative entropy by $(Ak/N)^2$ for *N* ≥ 2. These conclusions require
square integrability of the joint density. The entropy assumptions of
Corollary 1 alone do not provide this bound.

#### Square bounds from the particle equation

For a smooth periodic drift *b* on the full configuration space,
[`Equation`](JabinWang/PeriodicEquation.lean) uses spatial tests, continuous
traces and the integrated equation on each time prefix.
[`of_particles`](JabinWang/PeriodicParticle.lean) derives it from a
Proposition 1 solution with zero external field when the interaction
rows have smooth periodic representatives. This includes the gradient
example above. For *σ* > 0, *r* ≥ 0 and $`\mathrm{div}\,b\ge -r`$,
[`Equation.normSq_le`](JabinWang/PeriodicSquare.lean) gives
$`\|p_t\|_2^2\le e^{rt}\|p_0\|_2^2`$ whenever the initial density is
square integrable. For *p*<sub>0</sub> = 1, [`Equation.centered`](JabinWang/PeriodicGrowth.lean)
also gives
```math
\|p_t-1\|_2^2 \le e^{rt+1}t^2\|\mathrm{div}\,b\|_2^2.
```
For the [repulsive potential](JabinWang/RepulsiveSquare.lean) with
$\Delta U=-rU$, *U* ≤ 1, $\int U=0$ and $\int (1-U)^2\le V$,
the divergence moment is at most $r^2(V-1)$. The cosine example
has *r* = 8*π*<sup>2</sup> and *V* = 4 independently of *N* and *d*.

The proof [convolves the weak equation](JabinWang/PeriodicFlux.lean)
with a [product of periodized bumps](JabinWang/JointMollifier.lean).
The [flux error](JabinWang/JointApproximation.lean) in each direction
is bounded by an arbitrarily small multiple of the mollified density.
[Integration by parts](JabinWang/PeriodicEnergy.lean) and
[positive diffusion](JabinWang/PeriodicEnergyBound.lean) control this
error. The [time estimate](JabinWang/PeriodicGronwall.lean) is applied
at a fixed smoothing scale. Finally [duality and truncation](JabinWang/JointSquareDual.lean)
pass the bound to each original time slice. No space derivative of
the unsmoothed density is required in this argument.

#### Stability and exactly uniform one-particle laws

For two weak solutions with square-integrable initial densities and
the same smooth periodic drift and positive diffusion,
[`Equation.stability`](JabinWang/PeriodicStability.lean) proves
```math
\|p_t-q_t\|_2^2\le e^{rt}\|p_0-q_0\|_2^2.
```
In particular the solution is unique as a spatial almost-everywhere
class at each fixed time. The same [energy comparison](JabinWang/PeriodicDifference.lean)
allows a translation by any period of the drift. For uniform data
this yields [translation invariance](JabinWang/PeriodicInvariance.lean).
If every simultaneous translation is a period, [averaging the
translation](JabinWang/PeriodicOneSite.lean) proves that **each**
one-particle law remains uniform.

For a particle drift built from differences of positions, simultaneous
translations are automatic. With the above divergence bounds,
[`PeriodicFlow.particle_bounds`](JabinWang/PeriodicMarginals.lean)
applies to solutions from Proposition 1 with exact uniform product
initial data and zero external field. Put
$`A_T^2=e^{rT+1}\max(1,\|\mathrm{div}\,b\|_2^2)`$.
For every selection of *k* distinct labels, *N* ≥ 2, 0 ≤ *t* ≤ *T*,
```math
\|p_{t,k}-1\|_1\le A_T\min(t,1)\,k/N,\qquad
\int p_{t,k}\log p_{t,k}\le (A_T\min(t,1)\,k/N)^2 .
```
The [repulsive case](JabinWang/RepulsiveMarginals.lean) uses
$r^2(V-1)$ in place of the divergence moment. Here the uniform
one-site identity is a conclusion of the equation.

#### Entropy production and uniqueness from a restricted family of tests

[**`PeriodicFlow.Budget.rigidity`**](JabinWang/PeriodicRigidity.lean)
compares two weak particle laws using only the tests seen by a common
family of averaging kernels. This is an additional result for the
models below. It does not assert uniqueness for every kernel in Theorem 1.

Write $S(p)=\int p\log p$ for a probability density. For each particle
coordinate *a*, let *C*<sub>*a*</sub>(*t*) bound the
[dual Fisher information](JabinWang/PeriodicFisherDual.lean)
```math
-2\int p_t\,\partial_a g-\int p_t\,g^2\le C_a(t)
```
for all smooth periodic *g*, almost everywhere in time. Define
```math
P(p,C)=S(p_T)+\sigma\int_0^T\sum_a C_a(t)\,dt
+\int_0^T\int p_t\,\mathrm{div}\,b\,dt.
```
Here *b* is a smooth periodic drift and *σ* ≥ 0. For every
*ε* > 0 take a smooth symmetric probability kernel *k* such
that *b* varies by at most *ε* in each component and
$`\mathrm{div}\,b`$ by at most *ε* on pairs with $k(x-y)>0$.
Both laws must satisfy the weak equation with drift *b* for
$y\mapsto k(x-y)$ on each time prefix. The kernel may average entire
coordinates. The [quantitative estimate](JabinWang/PeriodicRigidity.lean)
is
```math
\|p_T-q_T\|_1^2\le 4(P(p,C)+P(q,D)).
```
When (8) gives $P(p,C),P(q,D)\le0$, the terminal laws coincide and
both inequalities are equalities.

The [regularized entropy estimate](JabinWang/PeriodicBudget.lean) uses
$`k*p+\varepsilon^2`$. The [flux error](JabinWang/PeriodicFluxControl.lean)
is controlled by *ε* times an integrable function independent
of the kernel. Passing to zero recovers [all initial entropy tests
resolved by the kernels](JabinWang/PeriodicReverseTest.lean).
Applying this argument to the midpoint uses [linearity of the
directional bounds](JabinWang/PeriodicMixture.lean) and the [quantitative
entropy gap](JabinWang/PeriodicMidpoint.lean). With the full equation,
[**`Budget.contraction`**](JabinWang/PeriodicEntropyContraction.lean)
gives contraction of Jensen–Shannon divergence for arbitrary initial
laws satisfying the entropy inequalities. This yields uniqueness with
finite initial entropy, including densities outside *L*<sup>2</sup>.

#### Exact balance and uniqueness for particle solutions

[**`theorem1_resolved`**](JabinWang/Theorem1Resolved.lean) keeps all the
estimates of Theorem 1 and proves two integral identities under extra
hypotheses. The initial entropy is finite. A family of smooth periodic
tests $\mathcal A$ must recover the initial entropy by duality and
[resolve a smooth drift](JabinWang/PeriodicResolvedEntropy.lean).
For each test and accuracy, the kernels above must also control the
oscillation of that test. Their reflected translates and their
convolutions with arbitrary smooth periodic functions must lie in
$\mathcal A$.

The [smooth drift](JabinWang/PeriodicSmoothRows.lean) has external
components *H*<sub>*j*</sub> and pair components *K*<sub>*j*</sub>, with the diagonal omitted.
Its two divergences must match those of the original data. For every
test in $\mathcal A$, [component agreement](JabinWang/PeriodicVisibleDrift.lean)
is required only along coordinates differentiated nontrivially by the
test. For the field this means equality almost everywhere, and for the
kernel it means equality on periodic tests.

The proof uses the weak gradient to [split the Fisher information
into directional costs](JabinWang/PeriodicDirectionalCost.lean),
then passes to the [terminal cluster point](JabinWang/PeriodicInteriorTrace.lean)
without assuming integrability of the current up to *T*.
Duality and (8) [recover the terminal entropy](JabinWang/PeriodicResolvedEntropy.lean)
on the same tests on every prefix. Consequently the defect in (8)
vanishes, and the selected law is [strongly continuous](JabinWang/PeriodicResolvedPath.lean) in *L*<sup>1</sup>
on the closed interval. Both the absolute entropy and the relative
entropy per particle against any admissible reference are absolutely
continuous. Their increments equal the integrals of the respective
rates, with the full Fisher coefficient. The selected law is independent
of the reference.

[`PeriodicFlow.particle_uniqueness`](JabinWang/PeriodicExactSolution.lean)
also compares two Definition 2 solutions with the same initial data,
diffusion, tests and smooth drift, even when the original fields or
kernels differ. It identifies the weak gradients almost everywhere and
the laws at every essential trace. Values assigned arbitrarily at
exceptional times still need a choice of representative.

For a smooth periodic field and a smooth periodic mean-zero interaction,
[`PeriodicFlow.smooth_well_posed`](JabinWang/PeriodicWellPosed.lean)
combines this result with Proposition 1. Every finite-entropy initial
probability density gives a solution, unique in the above sense, with
exact dissipation. The [negative Sobolev and divergence hypotheses](JabinWang/PeriodicSmoothModel.lean)
follow from the coefficients themselves.

An explicit choice of tests works for [any list of distinct spatial
coordinates](JabinWang/PeriodicCoordinates.lean), kept for each particle.
Write *P* for this projection and take all smooth periodic tests of the
form *g*(*PX*). [Lifting mollifiers from the smaller torus](JabinWang/PeriodicCoordinateResolution.lean)
gives the required kernels. For this construction each smooth coefficient
must depend only on the retained coordinates. The [comparison with the
original system](JabinWang/PeriodicCoordinateModel.lean) only needs velocity
agreement in the retained directions and the two divergence identities.
The initial law can be any finite-entropy density *u*(*PX*). It need not
be uniform in the retained coordinates or factor over particle labels.

There is also a [converse](JabinWang/PeriodicCoordinateEntropy.lean)
for measurable finite-entropy probability densities. If *u* is the
density of *PX* under *p*, then
```math
S(p)=S(u)+D_{\rm KL}(p\Vert u\circ P),\qquad
\|p-u\circ P\|_1^2\le 2(S(p)-S(u)).
```
The [entropy chain rule](JabinWang/ImageEntropy.lean) holds for a
general measure-preserving map, using the [density of the image
law](JabinWang/DensityImage.lean). Both densities
[may vanish](JabinWang/VacuumEntropy.lean). Thus the retained tests
recover all the entropy exactly when the omitted coordinates are
independent of the retained ones and have joint uniform law.
[This property persists at every time](JabinWang/PeriodicCoordinatePath.lean),
and Jensen–Shannon contraction for two such solutions needs no separate
condition on the midpoint.

For these densities all the [transverse weak derivatives vanish](JabinWang/PeriodicCoordinateAnnihilation.lean).
A divergence-free field with zero retained components has [zero action
on tests](JabinWang/PeriodicCoordinateCurrent.lean) provided its action
is integrable against the density. The [space-time version](JabinWang/PeriodicCoordinateDynamics.lean)
uses only first-power integrability under the particle law. It applies
even when the one-particle marginals are nonuniform.

#### Tangential perturbations of a particle law

[`Proposition1Solution.add_solenoidal`](JabinWang/SolenoidalPerturbation.lean)
preserves the density, its weak gradient, all time traces, the equation
on each prefix, and estimates (8)–(10). It starts from a solution with
finite initial entropy and uniform one-particle marginals almost
everywhere in time. Add a divergence-free interaction
$L\in\dot W^{-1,\infty}$ and a periodic field *G* with zero
distributional divergence. In each coordinate where either added
component is active, the density must have zero weak derivative for
every label. [Independent translation symmetries](JabinWang/PeriodicDirection.lean)
of a smooth particle drift give this property for uniform initial data.

For each ordered pair *i* ≠ *l* and every regularization scale *n*,
[transfer the derivative](JabinWang/SolenoidalSmoothing.lean) from a
smooth configuration test *g* to *L*<sub>*n*</sub> to obtain
```math
\sum_j\int p\,\partial_{i,j}g\,L_{n,j}(x_i-x_l)
=-\int p\,g\,\mathrm{div}\,L_n(x_i-x_l)=0.
```
The [sum vanishes](JabinWang/TangentRows.lean) before passing to the
pair limits. The [divergence action](JabinWang/KernelAddition.lean)
in (8) is unchanged on every prefix.

For the external term, the [law](JabinWang/UniformCoordinates.lean) of *x*<sub>*i*</sub>
under the space-time measure up to *s* is *s* times cell volume.
The [regularized divergence identity](JabinWang/RegularizedField.lean)
and strong *L*<sup>1</sup> convergence thus yield
[the current formula](JabinWang/TangentCurrent.lean)
```math
\int G(x_i)\cdot\nabla_i g\,d\mu_s
=-\int g\,\mathrm{div}\,G(x_i)\,d\mu_s.
```
This formula also holds for bounded nonzero divergence. The transfer
uses the zero-divergence case. [Recovery of (9) and (10)](JabinWang/Proposition1.lean)
for the new system uses the new kernel norms and does not require an
essential bound on *G*.

#### Nonuniform initial laws and the exact current criterion

[**`PeriodicFlow.coordinate_well_posed`**](JabinWang/PeriodicCoordinateWellPosed.lean)
starts with smooth periodic *H*, *K* depending only on the retained
coordinates and with $\int K=0$. Choose a probability density *u*(*PX*)
of finite entropy, with arbitrary correlations in the retained
configuration. The [comparison evolution](JabinWang/PeriodicCoordinateSolution.lean)
is fixed before the [transverse field](JabinWang/PeriodicCoordinateCoefficients.lean) *G* and kernel *L*
are specified. Both additions have zero divergence and zero components
in the retained directions, and $L\in\dot W^{-1,\infty}$.

Every Definition 2 solution with these data agrees with the comparison
evolution. In particular the initial law alone determines the solution
and its gradient for a fixed comparison system. The [existence
criterion](JabinWang/PeriodicCoordinateCriteria.lean) is
```math
\int_0^s\int \rho_t(X)\,|G(x_i)|\,dX\,dt<\infty
\quad\text{for every }i\text{ and }0<s<T,
```
where *ρ* is the comparison evolution. The proof [recovers compact
tests](JabinWang/CompactOfPrefixes.lean) using only such prefixes.
For the full conclusion of Proposition 1 the criterion is the same
integrability up to *s* = *T*. One sufficient condition is that $|G|$
have a bounded divergence potential after centering. In that case the
[perturbation theorem](JabinWang/PeriodicCoordinatePerturbation.lean)
gives the same law, gradient, estimates and exact dissipation for all
the perturbed systems.

[**`PeriodicFlow.single_well_posed`**](JabinWang/PeriodicSingleWellPosed.lean)
removes the current condition altogether when each particle has a single
retained coordinate. Under the same divergence assumptions every
admissible transverse perturbation has a solution, with unique traces
and exact dissipation. In fact, for every $a\in L^1(\Pi^d)$ and every
label *i*,
```math
\int_0^T\!\int \rho_t(X)\, |a(x_i)|\,dX\,dt < \infty .
```
This [integrability theorem](JabinWang/PeriodicSingleCurrent.lean) uses
a [one-dimensional average](JabinWang/PeriodicCoordinateProfile.lean)
of $|a|$ with the same action on all retained tests. Its centered
primitive is bounded. [Truncating the density](JabinWang/PeriodicCoordinateTransfer.lean)
transfers the resulting first moment to $|a|$ itself. For instance, the
[repulsive interaction with transverse perturbations](Checks/RepulsionNonuniform.lean)
admits any finite-entropy initial density in the active coordinates.
[Extension by the uniform law](JabinWang/PeriodicProjectedInitial.lean)
preserves the total initial entropy exactly. The sharp rates in the
following section use the special choice *u* = 1.

#### Infinite initial drift moments and convergence on growing time intervals

In two dimensions take the repulsive cosine in the vertical direction,
add the horizontal [line distribution](Checks/RepulsionSingular.lean),
and let $F(x,y)=(y^{-1/2},0)$ on 0 < *y* < 1, extended periodically with
value zero at integers. Its distributional divergence is zero. Draw one
particle from the [density](Checks/InitialShearDensity.lean)
$u(x,y)=1/(2\sqrt y)$, the rest from the uniform distribution, and
choose the exceptional label uniformly. The joint density is
```math
p_N(X)=\frac1N\sum_{i=1}^N u(x_i,y_i).
```
It is [exchangeable](JabinWang/RandomLabel.lean) and
$\int p_N\log p_N\le\int u\log u=1-\log 2$. Nevertheless
*p*<sub>*N*</sub> ∉ *L*<sup>2</sup> and $\int p_N|F(x_i,y_i)|=\infty$ for
[every label](Checks/InitialShearLaw.lean).

[**`InitialShear.evolution`**](Checks/InitialShearEvolution.lean) supplies
a joint density and gradient for Proposition 1 and Theorem 1, with
*r* = 1 and $\sigma_N=\sigma>0$. Every Definition 2 solution with these
data has the same traces and weak gradient. For every label the speed
has a finite integral over the entire space-time law. Its slice integral
$`m_i(t)=\int \rho_N(t,X)|F(x_i,y_i)|\,dX`$ satisfies
```math
\mathrm{ess}\,\lim_{t\downarrow0} m_i(t)=+\infty,
\qquad \lim_{s\downarrow0}\frac1s\int_0^s m_i(t)\,dt=+\infty .
```
The [trace argument](JabinWang/MomentTrace.lean) tests bounded
minorants of the speed. The [average limit](JabinWang/MomentAverage.lean)
is unchanged by any reassignment of null time slices.

A [translation identity](JabinWang/RandomLabelTranslation.lean) shows
that the one-site bias preserves the initial expectation of any smooth
statistic invariant under simultaneous shifts of all particles. The
centered interaction energy therefore still has mean zero. The
[free-energy inequality](JabinWang/RandomLabelEnergy.lean) for the
common smooth comparison gives, with $C_\sigma=1-\log 2+1/\sigma$,
```math
\sup_{0\le t\le T} H_N(t)\le \frac{C_\sigma}{N},
\qquad
\sup_{0\le t\le T}\|\rho_{N,k}(t)-1\|_1
\le \sqrt{\frac{2 k C_\sigma}{N}} .
```
These [suprema for the selected law](Checks/InitialShearBounds.lean)
agree with the essential suprema for the original solutions, with the
marginal error maximized over all choices of labels.
[**`InitialShear.Family.weak`**](Checks/InitialShearChaos.lean) gives
strong propagation of chaos for $k_N=o(N)$ on arbitrary positive
intervals $[0,T_N]$, even when *T*<sub>*N*</sub> grows without bound.

#### Exact marginal orders for the repulsive cosine

[**`matched_rates`**](Checks/RepulsionMatched.lean) constructs a single
family satisfying Proposition 1 and Theorem 1 with the uniform initial
product, *F* = 0, and $\sigma_N=\sigma>0$. For *N* ≥ 2, any
1 ≤ *k* ≤ *N*, any ordered selection of distinct labels and
0 ≤ *t* ≤ *T*, put
```math
a_{N,k}(t)=\min(t,1)\frac{k-1}{N}.
```
There are explicit positive constants independent of $N,k,d,t$ such that
```math
c_{\sigma,T} a_{N,k}(t)\le \|p_{t,k}-1\|_1\le C_T a_{N,k}(t),
```
```math
c_{\sigma}a_{N,k}(t)^2\le \int p_{t,k}\log p_{t,k}
\le \int (p_{t,k}-1)^2\le C_T^2 a_{N,k}(t)^2.
```
The [variation estimates](Checks/RepulsionLinear.lean) also hold for
the ordinary and essential time suprema with $a_{N,k}(T)$. The
[entropy lower bound](Checks/RepulsionMarginalEntropy.lean) is
independent of *T*. For fixed *k* ≥ 2 and any fixed positive time,
`fixed_not_little_o` formally excludes an $o(1/N)$ variation error.
For *k* = 1 both errors vanish. These are the exact orders for this
interaction. The biased initial data permitted by (13) can still
produce an error of order *N*<sup>−1/2</sup> at fixed *k*.

For the lower bound, the [fourth moment](Checks/RepulsionFourth.lean)
of 1−*U*<sub>*k*</sub> is at most 384*e*<sup>8</sup> by the moment estimate in Theorem 3
applied to the sine and cosine sums. The argument uses
[the inequality](JabinWang/VariationMoment.lean)
```math
\left|\int f g\right|^2\le \|f\|_1\,\|f\|_2\,\|g\|_4^2
```
with $f=p_{t,k}-1$ and $g=1-U_k$. The exact projection identity gives
the signal, and [second-order contraction](Checks/RepulsionLinearScale.lean)
controls $`\|f\|_2`$ at the same scale. A separate one-sided entropy
estimate yields the lower bound for the unnormalized relative entropy.

#### The same sharp rates with a line interaction and an unbounded field

[**`singular_matched_rates`**](Checks/RepulsionSingularRates.lean)
gives a two-dimensional example with identical initial laws and
diffusivities. Write (*x*, *y*) for a point of the unit torus. The
[interaction and field](Checks/RepulsionSingular.lean) are
```math
K=(dx\otimes\delta_0-dx\,dy,\ 4\pi\sin(2\pi y)\,dx\,dy),\qquad
F=(\{y\}^{-1/2},0)
```
with the shear set to zero at the integers. The horizontal interaction
has no *L*<sup>1</sup> density. Pairing $`\mathrm{div}\,K`$ with $-\cos(2\pi y)$
gives −4*π*<sup>2</sup>. The shear belongs to *L*<sup>1</sup> and fails to belong to
*L*<sup>2</sup> under **each** particle projection on every positive time prefix.

[**`simultaneous`**](Checks/RepulsionSimultaneous.lean) chooses a
single family of solutions before the transverse perturbations are
specified. It works for [every solenoidal perturbation](Checks/RepulsionTransverse.lean)
whose component in the direction of the active cosine is zero.
The [symmetry of the smooth model](Checks/RepulsionSymmetry.lean)
provides all the weak derivative identities. The same *a*<sub>*N*, *k*</sub>,
constants and entropy bounds apply to this family, including the
line and shear above. At fixed positive time neither the normalized
particle entropy nor the *k*-particle variation for fixed *k* ≥ 2
is $o(1/N)$. For $1\le k_N\le N$, convergence in variation is
equivalent to $k_N/N\to0$ at any fixed positive time, in the
closed-interval supremum, and in the essential supremum.

[**`simultaneous_unique`**](Checks/RepulsionUnique.lean) identifies
**every** solution of Definition 2 with this family, for the stated
initial data and diffusion. Only the active coordinate of each particle
is needed for the [weak equation and entropy recovery](Checks/RepulsionObserved.lean).
Exchangeability, uniform one-site laws, and all the two-sided estimates
follow for [every essential trace](Checks/RepulsionSharpTrace.lean) and
simultaneously for all marginals at almost every time of the input law.
For the [line and shear system](Checks/RepulsionSingularUnique.lean),
the weak gradient is unique and (8) is an equality on every prefix for
the selected law. The drift fails the square integrability test even
when evaluated on the original space-time law.

The [sequence results](Checks/RepulsionTransverseFamily.lean) allow
the transverse perturbations and positive time horizons *T*<sub>*N*</sub> to vary
with *N*. At trace times $t_N\in[0,T_N]$, the largest *k*<sub>*N*</sub>-label
variation tends to zero exactly when
$(k_N/N)\min(t_N,1)^2\to0$. For the closed-interval supremum or the
[essential supremum of the original laws](JabinWang/VersionErrors.lean)
use *T*<sub>*N*</sub> in place of *t*<sub>*N*</sub>. The fixed-time obstruction to $o(1/N)$
also holds for these solutions.

### Wasserstein distance in Remark 5

[Remark 5](JabinWang/Remark5.lean) uses the laws on the quotient
$\Pi^d=(\mathbb R/\mathbb Z)^d$. The metric is the maximum of the
geodesic distances on the circles, across all coordinates and labels.
Its diameter is at most 1/2 for every *d* and *k*. The
[pushforward identities](JabinWang/TorusLaw.lean) identify the law of
(7) with projection onto the observed labels and the reference law with
the product of *k* copies of the one-particle law. A
[measurable inverse](JabinWang/TorusLawEquality.lean) on the half-open
cell recovers the original densities almost everywhere.

For *p* ≥ 1, `wasserstein` is the *p*-th root of the infimum of
the *p*-th distance moments over [all couplings](JabinWang/TransportPlan.lean).
The [triangle inequality](JabinWang/TransportTriangle.lean) follows from
[gluing by conditional kernels](JabinWang/TransportGluing.lean) and
Minkowski's inequality. Distance zero is equivalent to equality of the
two laws.

A [coupling of the common density](JabinWang/DensityOverlap.lean)
$\min(f,g)$ on the diagonal leaves mass $`\|f-g\|_1/2`$ on each side.
Couple the remainders independently. Applying Pinsker's inequality gives

```math
W_p(\rho_{N,k},r^{\otimes k})
\le \frac12\left(\frac{\|\rho_{N,k}-r^{\otimes k}\|_1}{2}\right)^{1/p}
\le \frac12\left(\frac{k H_k(\rho_{N,k}\mid r^{\otimes k})}{2}\right)^{1/(2p)} .
```

This uses the entropy of the marginal itself and requires no symmetry.
The inequalities also hold for the cost functional with 0 < *p* < 1.
[Optimal plans](JabinWang/TransportOptimum.lean) exist on compact
metric spaces. The [limit of couplings](JabinWang/TransportLimit.lean)
retains the two marginal constraints via the
[Riesz–Markov–Kakutani theorem](JabinWang/CompactLaw.lean).
Consequently [the closed interval supremum](JabinWang/TransportTrace.lean)
for the selected laws equals the essential supremum for the original
versions, even if the terminal cluster is not known to be unique.
A [terminal label example](Checks/TransportLabels.lean) shows why
an arbitrary pointwise assignment can spoil this equality.

For exchangeable laws, [the uniform estimate](JabinWang/TransportChaos.lean)
replaces *H*<sub>*k*</sub> by the joint entropy per particle. If this is at most
*C*/*N*, the bound becomes $\tfrac12(kC/(2N))^{1/(2p)}$ uniformly over
time and all ordered selections of *k* distinct labels. The
[rate theorems](JabinWang/TransportRate.lean) start from the PDE
hypotheses of Corollary 1 or the two-sided quadratic viscosity estimate.
They also prove convergence for $k=o(N)$. For fixed *k*,
`remark5_convergence` only needs convergence of the initial entropy
per particle to zero and of the diffusivities to a positive limit.

The [Euclidean product metric](JabinWang/EuclideanTorus.lean) takes
the square root of the sum of squared shortest circle displacements.
The [Lipschitz pushforward estimate](JabinWang/TransportMap.lean)
gives $`W_p^{\max}\le W_p^{\mathrm{Eucl}}\le\sqrt{kd}\,W_p^{\max}`$.
Thus for this metric the [explicit estimate](JabinWang/EuclideanTransport.lean)
is $`\tfrac12\sqrt{kd}\,(kC/(2N))^{1/(2p)}`$.
The factor matters for growing orders. The sublinear-order convergence
above uses the maximum metric.

### Compactly supported time tests

[Theorem 1 with local tests](JabinWang/Theorem1Interior.lean) uses only
smooth time cutoffs with compact support in $(-\infty,T)$. Tests may
be nonzero at the initial time. On the particle side, [Definition 2](JabinWang/InteriorParticle.lean)
requires finiteness of the regular current on these tests and the
inequality (8) for almost every time. Integrability of the scalar
interaction through *T* is unnecessary.

The [scalar time argument](JabinWang/InteriorTime.lean) uses a smooth
cutoff times a backward primitive. On each shorter interval the Fisher
integral at one later good time controls the [moving drift](JabinWang/ConfigurationTime.lean).
In the [reference equation](JabinWang/InteriorFlux.lean), mass conservation
and the spatial estimates give integrability through *T* and recover
arbitrary moving tests. The essential first-order size is monotone in
the length of the interval. A countable exhaustion therefore gives
[one bound](JabinWang/InteriorEstimate.lean) with the same full-interval
coefficient.

The conclusion of `theorem1_interior` holds almost everywhere for the
input densities and at **every** time for selected representatives.

- [Overlapping intervals](JabinWang/InteriorJoint.lean) determine a single
  weakly continuous joint law on [0, *T*). Every interior slice and the
  initial law are uniquely determined up to spatial null sets.
- [Entropy compactness](JabinWang/EntropyCompactness.lean) gives a terminal
  density along times when the entropy approaches its lower limit.
  [Selecting this law](JabinWang/ClosedTraces.lean) makes the entropy
  lower semicontinuous on [0, *T*]. Its [cluster property](JabinWang/EssentialCluster.lean)
  refers to the original densities and ignores any null set of times.
- The [dual test argument](JabinWang/TraceEstimate.lean) proves finiteness
  and the estimate for **every** such cluster law. The local formulation
  alone does not assert uniqueness of the terminal cluster. If the
  original densities have continuous traces, `theorem1_interior_continuous`
  applies to them directly, including at *T*.

The [checks](Checks/Interior.lean) apply this construction to an
unbounded shear and show that changing a terminal value alone cannot
alter the limiting uniform law.

#### The endpoint term in (6)

[**`theorem1_endpoints`**](JabinWang/EndpointSolution.lean) starts with
Definition 2 and finite initial entropy. For the same representative
*q* used in all reference comparisons it proves, for 0 ≤ *s* < *T*,

```math
\int q(s)\varphi(s) = \int \rho_N(0)\varphi(0)
+ \int_0^s\!\int \rho_N
  \left(\partial_u \varphi + \sigma_N\Delta\varphi
       + \sum_i F(x_i)\cdot\nabla_i\varphi\right)
+ \mathcal I_{K,s}(\varphi).
```

The [formula](JabinWang/PrefixEquation.lean) allows every smooth
space-time test periodic in the particle positions. It includes
finiteness of the regular integral and convergence of the off-diagonal
regularizations defining $\mathcal I_{K,s}$. The initial law and both
space-time actions use the input density. Only the endpoint pairing
uses *q*. Smooth stationary tests determine that law uniquely.

At *s* = *T* this formulation is [equivalent](JabinWang/CurrentEquation.lean)
to $`\int_0^T\!\int \rho_N |F(x_i)|<\infty`$ for each label *i*.
Necessity follows by isolating one coordinate and using sine and cosine
tests. Under this condition every selected terminal law is the
[essential limit](JabinWang/CurrentTraces.lean) and *q* is continuous
against all bounded measurable observables on [0, *T*].

Two sufficient conditions are $F\in L^{d+1}$, including the bounded
case of Proposition 1, and a [bounded divergence potential for the
centered speed](JabinWang/PotentialCurrent.lean). The latter argument
also works for a majorant of the speed up to an additive constant.
The [power estimate](JabinWang/PowerCurrent.lean) uses the Fisher
bound for a single marginal. Neither condition enters the relative
entropy bound. In the [inverse square root shear example](Checks/EndpointLabels.lean),
a normalized density with a biased last slice satisfies Definition 2
and fails the terminal formula. The selected law satisfies it.

#### A quadratic bound for the terminal current

[**`theorem1_form`**](JabinWang/Theorem1Form.lean) starts from a
Definition 2 solution with finite initial entropy. Suppose the speed
$`k=\|F\|`$ has a [quadratic form bound](JabinWang/FormBound.lean)
with constant *C* on the unit torus. This means that *k* is integrable
and every smooth periodic real *u* satisfies

```math
\int |k|u^2\le C\int\bigl(u^2+|\nabla u|^2\bigr).
```

The conclusion includes the full current, a joint limit, (6) at every
endpoint and the simultaneous estimates of Theorem 1. The same law
works for every reference. These additional speed conditions concern
the terminal equation. The entropy comparison itself still uses only
the hypotheses of [Theorem 1 from Definition 2](#theorem-1-from-definition-2).

* Every *W*<sup>1, 1</sup> multiplier has such a
  [quadratic bound](JabinWang/FormComparison.lean) by testing on *u*<sup>2</sup>.
* For *d* ≥ 2, weak *L*<sup>*r*</sup> suffices when *r* > 1 and 2*r* ≥ *d*.
  [**`theorem1_weak_critical`**](JabinWang/Theorem1Form.lean)
  specializes this to weak *L*<sup>*d*/2</sup> for *d* > 2.
  The [distribution estimate](JabinWang/WeakDistribution.lean)
  uses real exponents, including half-integers.
* For any other periodic observable *k* with the same type of form
  bound, [**`ClosedEntropySolution.form_estimate`**](JabinWang/FormEstimate.lean)
  bounds the mean over labels of
  $`\int_0^t\!\int |k(x_i)|\rho_N`$ by
  $C(t+\mathrm{fisherBudget}(t)/4)$, with the budget from (9).
  This holds on every prefix and requires no exchangeability.

The [dyadic argument](JabinWang/EnergyPairing.lean) uses levels
$`U_a=\{|u|\ge a\}`$ and weights $w(a)=a^2 |U_a|^{1-1/r}$.
A smooth cutoff *b*<sub>*a*</sub> of height *a* rises between *a* and 2*a*.
The [one-step estimate](JabinWang/EnergyLevels.lean) gives
$`w(2a)\le w(a)/2+C_{d,r}\|b_a\|_{H^1}^2`$.
If the level measure drops sufficiently fast, the first term suffices.
Otherwise the [support estimate](JabinWang/EnergySupport.lean)
controls the next level. The [sum of the costs](JabinWang/EnergyBudget.lean)
is bounded uniformly over the number of levels, since the derivative
bands are disjoint. Sending the smallest height to zero gives the form bound.

To apply it to a weak solution, [project the law and its score](JabinWang/TorusScore.lean)
and smooth both with a nonnegative periodic kernel. Cauchy–Schwarz
controls the squared derivative of the smoothed density by that
density times the smoothed second moment of the score. Testing on
[the square root with a positive shift](JabinWang/FormDensity.lean)
and removing the shift retains the coefficient 1/4 even on the
vacuum. [Fatou's lemma](JabinWang/FormIntegration.lean) recovers the
absolute integral under the original law.

#### Material log balance at the last time

[**`theorem1_common_traces`**](JabinWang/CommonTraces.lean) makes
a single choice of *q* before quantifying over all reference solutions
and reference diffusivities. For every continuous version *v* of such
a reference, put $A_v(s)=\int q(s)\log(v(s)^{\otimes N})$. The
[closed balance](JabinWang/ClosedLogBalance.lean) gives
```math
 A_v(s)-A_v(0) = \int_0^s \! \int q(u,X)\,g(u,X)\,dX\,du
 \qquad (0\le s\le T).
```

The [rate](JabinWang/MaterialLogRate.lean) combines the material
derivative of the reference log density, the centered vector and
matrix corrections, and the cross term between the two scores.
Using (2) inside the material derivative gives integrability up to
*T* under the hypotheses of Theorem 1. In particular this identity
does not need the terminal current condition for general tests in (6).

The pairing *A*<sub>*v*</sub> is absolutely continuous. All essential cluster
laws at a time give the same value for this pairing, even at *T*.
Subtracting it from the absolute entropy gives
[lower semicontinuity](JabinWang/RelativeSemicontinuity.lean) of
each normalized relative entropy on the closed interval. Both the
paper's bound and the quadratic bound hold there. A
[check with a line interaction](Checks/CommonHeat.lean) uses the
same corrected terminal density for every positive heat diffusivity.

#### Strong attainment of the initial law

[**`theorem1_initial`**](JabinWang/Theorem1Initial.lean) also proves
```math
 \lim_{s\downarrow 0}\|q(s)-\rho_N^0\|_1 =
 \mathrm{ess}\,\lim_{s\downarrow 0}\|\rho_N(s)-\rho_N^0\|_1=0
```
and convergence of the corresponding initial relative entropies,
with finite initial absolute entropy. No positive lower bound on the
particle density is needed.

Let *D*(*s*) be the right side of (8) minus its left side for *q*.
The [production formula](JabinWang/AbsoluteRate.lean) represents
the singular divergence using the particle score. It yields a single
integrable rate *b* for the absolute entropy ceiling. With
*A*<sub>*v*</sub> as above and *H*<sub>*N*</sub>(*s*) computed from *q* and *v*, the
[exact balance](JabinWang/ClosedRelativeBalance.lean) is
```math
 N(H_N(s)-H_N(0))+D(s)=\int_0^s (b(u)-A_v'(u))\,du.
```
The same defect works for every reference. It is nonnegative, upper
semicontinuous and zero at time zero. Consequently it is continuous
there. This argument uses only the initial-time inequality in (8).

The [strong trace proof](JabinWang/InitialTrace.lean) uses a
[quantitative dual estimate](JabinWang/EntropyGap.lean). If $G(p,\varphi)$
is the difference between entropy and its dual lower bound at a bounded
test *φ*, then
$`\|p-p'\|_1^2\le 4(G(p,\varphi)+G(p',\varphi))`$.
Weak convergence and entropy continuity make a single test effective
for both densities. The same argument applies at any continuity point
of *D* before *T*, and at *T* with the current condition above.
A [counterexample](Checks/InitialLabels.lean) changes the assigned
laws at $1/(n+1)$. Every slice is normalized and exchangeable, yet
the original densities have no ordinary strong limit at zero.

### First-order interaction estimate

The proof uses a different integration by parts for the matrix term.
This avoids a growth assumption on $`\|\nabla^2 r\|_{L^\infty_t L^p_x}`$
as *p* → ∞. At a good time let $`m(dx)=r(x)\,dx`$, let
$\ell=\nabla\log r$, and let *u*<sub>*i*</sub> be the particle score. For the matrix
potential *W* of the divergence-free part of *K*, set

```math
Z_{ab}(x,y)=\ell_a(y) W_{ab}(y-x),\qquad
C_{ab}(y)=\int \ell_b(x)Z_{ab}(x,y)\,m(dx).
```

For *i* ≠ *j*, simultaneous translation of *x*<sub>*i*</sub>, *x*<sub>*j*</sub> leaves $W(x_i-x_j)$
unchanged. The [weak product rule](JabinWang/PairWeight.lean) gives

```math
\mathbb E_{\rho_N}\!\left[
\left((u_{i,b}-\ell_b(x_i)) \ell_a(x_i)+\frac{\partial_{ab}r(x_i)}{r(x_i)}\right)
W_{ab}(x_i-x_j)\right]
=-\mathbb E_{\rho_N}\!\left[u_{j,b} Z_{ab}(x_j,x_i)\right].
```

The [mean-field identity](JabinWang/TransposedMean.lean) replaces the
reference average on the left by $-\mathbb E_{\rho_N} C_{ab}(x_i)$.
The diagonal uses $W(0)=0$. The proof keeps the reference subtraction
even when *N* = 1. Let $\widetilde Z$ denote subtraction of the row mean
under *m*. The weak double divergence identity implies that

```math
\phi(x,y)=\sum_{a,b}\bigl(\ell_b(x)\widetilde Z_{ab}(x,y)-C_{ab}(y)\bigr)
```

has [both cancellations](JabinWang/TransposedCentering.lean) and
$`|\phi|\le 3d^2g^2\|W\|_\infty`$. The [matrix identity](JabinWang/MatrixTransfer.lean)
combines the original Hessian and score terms into the negative of
a score fluctuation for *Z* and a pair average for *ϕ*.
[Theorems 3 and 4](JabinWang/FirstOrderReduction.lean) control these
two terms. The bounded vector part retains its usual estimate.

The finite power has a separate analytic role. A
[dyadic comparison of mollifications](JabinWang/MarginalPower.lean)
uses the first moment of the particle score to integrate functions in
*L*<sup>*d*+1</sup> against a particle marginal. Applying this to the square of
the Hessian envelope gives [uniform bounds under translation](JabinWang/ParticleSquare.lean).
These bounds justify both the weak product rule and the
[logarithmic test limits](JabinWang/PowerMaterial.lean).
The [time integration](JabinWang/PowerEstimate.lean) applies the
spatial estimate only on a full-measure set of good times.

### Related results

The original proof with the additional finite Hessian growth rate
remains available. The following statements expose its intermediate
hypotheses.

| Lean theorem | Inputs supplied at this stage |
| --- | --- |
| [`theorem1_with_hessian_growth`](JabinWang/Theorem1Particle.lean) | Space-time tests and a finite [Hessian growth rate](JabinWang/HessianSize.lean) |
| [`theorem1_particle`](JabinWang/Theorem1Particle.lean) | The two test classes for (6), with distributional pair actions |
| [`theorem1_spaceTime`](JabinWang/Theorem1Flux.lean) | The centered particle equation with the mean velocity and empirical fluctuations |
| [`theorem1_torus_flux`](JabinWang/Theorem1Flux.lean) | Product tests for (2), with the material equation and the particle equation in the [conclusion](JabinWang/Theorem1Divergence.lean) |
| [`theorem1_torus_pde`](JabinWang/Theorem1PDE.lean) | Measurable spatial derivatives, normalization at almost every time and the expanded source on the cover |
| [`theorem1_divergence`](JabinWang/Theorem1Distributional.lean) | Upper bounds on the initial entropy, the weak divergence and the Hessian growth rate |
| [`theorem1_of_external_tests`](JabinWang/Theorem1Divergence.lean) | A measurable time derivative, the expanded PDE and finite periodic drift tests |
| [`theorem1_material_slab`](JabinWang/MaterialEstimate.lean) | Continuous reference data, a spatial envelope for the drift and the equation with the material derivative |
| [`theorem1_negativeSobolev`](JabinWang/Theorem1NegativeSobolev.lean) | The earlier bounded-field specialization |
| [`theorem1_kernel`](JabinWang/Theorem1Kernel.lean) | A quantitative kernel split, the PDE on Sobolev slices, bounded transport and square integrability of the lifted drift under the particle law |
| [`theorem1_sobolev`](JabinWang/Theorem1Sobolev.lean) | Bounds on the potentials, their column cancellation and the particle actions |
| [`theorem1_slab`](JabinWang/Theorem1Slab.lean) | A continuous reference and derivative bounds on the closed slab |

The following results also allow direct use of an existing extension.

| Lean theorem | Times covered | Additional time condition |
| --- | --- | --- |
| [`theorem1_torus_moments_ae`](JabinWang/Theorem1Moments.lean) | Almost every $t\in[0,T]$ | None beyond the solution and field hypotheses |
| [`theorem1_torus_test_trace`](JabinWang/Theorem1Reference.lean) | Every time for the dual bound of a fixed smooth joint test, *T* > 0 | Weak time balance for this test |
| [`theorem1_torus_reference`](JabinWang/Theorem1Reference.lean) | Every $t\in[0,T]$, with finite and lower semicontinuous relative entropy | Weak continuity of the joint law against smooth periodic tests |

The first result takes logarithmic derivatives as input. Apply
[`TorusReferenceMoments.log`](JabinWang/LogReference.lean) to use the
same reference hypotheses as in the other two results. The earlier
[envelope formulation](JabinWang/Theorem1Torus.lean) remains available.

The bound includes *k* = 0 and *σ*<sub>*N*</sub> = *σ*. At *T* = 0 the pointwise
result follows directly from the initial value. An almost-everywhere
statement alone gives no information on a singleton.

### Definition 1 and the kernel decomposition

[`NegSobolev`](JabinWang/NegativeSobolev.lean) represents a periodic distribution
by its action on smooth tests. The entropy argument uses potentials within
a factor of two of the infimum. In fact, [`NegSobolev.attained`](JabinWang/DualNorm.lean)
proves that a potential realizing the infimum always exists.

For a family of linear actions on smooth periodic tests, the
[dual characterization](JabinWang/DualNorm.lean) gives a potential bounded
entrywise by *C* ≥ 0 if and only if, for every component *i* and test *ϕ*,

```math
|F_i(\phi)|\le C\sum_j\int_{\Pi^d}|\partial_j\phi|.
```

The [gradient map](JabinWang/TestGradient.lean) takes values in a finite
sum of *L*<sup>1</sup> spaces. [Hahn–Banach extension](JabinWang/DualFactorization.lean)
preserves the estimate on that range. Restricting each component of the
extended functional to *L*<sup>2</sup> gives a [representing density](JabinWang/L1Dual.lean).
Indicator tests give its essential bound. Using the [sum norm](JabinWang/ProductL1Dual.lean)
keeps the same constant for every component, independently of the dimension.

The [decomposition proof](JabinWang/KernelDecomposition.lean) constructs
$`K=U+\mathrm{div}\,W`$ with $`\mathrm{div}\,\mathrm{div}\,W=0`$.
It centers the vector potential of $`\mathrm{div}\,K`$. For each bounded
zero-mean component *u* it uses the [periodic primitive](JabinWang/PeriodicPrimitive.lean)

```math
L_j(x)=\int_{[0,1)^d}\int_0^1 y_j u(x-\tau y)\,d\tau\,dy.
```

Then $`\mathrm{div}\,L=u`$. Subtracting these primitives from a matrix
potential of *K* gives *W*. [Resetting the lattice values](JabinWang/DiagonalVersion.lean)
enforces the self-interaction convention. All entries of *W*, *U* are bounded
by 4*k*. [Rescaling the estimate](JabinWang/EntropyRescale.lean) absorbs
this factor into 16 times the field constant given below.

The [translated double divergence](JabinWang/TranslatedColumn.lean) vanishes
against the [Sobolev Hessian](JabinWang/PeriodicColumn.lean) by strong
local *L*<sup>1</sup> [convergence](JabinWang/LocalMollification.lean). On each good
slice the convolutions in (2) are limits of the original distributions
tested on smooth approximations of $y\mapsto r(x-y)$. The
[identification of both limits](JabinWang/SobolevConvolution.lean) gives

```math
(K*r)_i=U_i*r+\sum_j W_{ij}*\partial_j r,
\qquad (\mathrm{div}\,K)*r=\sum_j U_j*\partial_j r.
```

[Regression tests](Checks/NegativeSobolev.lean) check the zero norm, the
diagonal for one particle and independence of the reference convolutions
from the chosen decomposition.

### Applications in Section 1.3

[`Theorem1Applications`](JabinWang/Theorem1Applications.lean) discharges
the two kernel conditions directly for the following three families.
The solution hypotheses are the compact equations and Definition 2.

* [**`theorem1_hamiltonian`**](JabinWang/HamiltonianKernel.lean)
  uses only *H* ∈ *L*<sup>∞</sup> on the phase torus, with diffusion in all
  position and momentum variables. For the standard symplectic matrix *J*,
  the row divergence of *JH* has components $(\nabla_pH,-\nabla_qH)$ in
  the distributional sense. Its kernel norm is at most $`\|H\|_\infty`$.
* [**`theorem1_collision`**](JabinWang/CollisionKernel.lean) takes
  $`K=\mathrm{div}(M\,1_{\{u\le0\}})`$ for *u* ∈ *L*<sup>1</sup> and a continuous
  skew matrix field *M*. The indicator can have a rough boundary.
  For constant *M* the action vanishes on tests supported wholly inside
  or wholly outside the set. [Centering the indicator](JabinWang/CollisionSize.lean)
  gives a bound of $\max_{ij}|M_{ij}|/2$.
* [**`theorem1_gradient`**](JabinWang/GradientKernel.lean) treats
  $K=\nabla\psi$. Bounded *ψ* gives the first negative Sobolev bound.
  For a periodic *C*-Lipschitz potential,
  [Rademacher's theorem and periodic integration by parts](JabinWang/LipschitzPartial.lean)
  identify the weak gradient with a bounded function. Each of the two
  negative Sobolev norms is at most *C* for the maximum norm on the cell.

In the first two applications,
[commutation of mixed derivatives](JabinWang/SkewPotential.lean)
cancels the double divergence. The matrix entries can be given only
almost everywhere on a single cell.

The [strip calculation](JabinWang/StripKernel.lean) includes the trace
at the periodic seam. With *M* = *J* in two dimensions and $u(x)=x_2-1/2$
on the cell, the horizontal component is the difference of the uniform
line measures at heights 0 and 1/2. The same distribution arises from
a discontinuous Hamiltonian. It has no *L*<sup>1</sup> representative and its
[kernel norm](Checks/StripCollision.lean) is exactly 1/2. The
[heat profile example](Checks/StripTheorem.lean) verifies a nonzero mean
velocity, the equations for both laws and the positive relative entropy
estimate against a moving reference in a singular shear.

#### The viscous vortex interaction in (3)

[**`theorem1_biot_savart` and `theorem1_biot_savart_functions`**](JabinWang/Theorem1Vortex.lean)
apply Theorem 1 to the field on the centered square

```math
K(x)=\alpha\frac{(-x_2,x_1)}{x_1^2+x_2^2}+R(x).
```

The [correction hypotheses](JabinWang/VortexCorrection.lean) require *C*<sup>1</sup>
regularity, matching normal components on opposite faces, zero divergence
on the square and zero spatial mean. The mean fixes the normalization in
Definition 1. Tangential jumps of the two terms can cancel. The singular
term takes value zero at the pole. For finite initial entropy the two
forms of Definition 2 are equivalent by `biotSavart_entropy_iff`.

For each component the [integral along its own coordinate](JabinWang/VortexCircle.lean)
is bounded in absolute *L*<sup>1</sup> norm by *π* before scaling. Subtracting
the mean along that coordinate gives a [bounded primitive](JabinWang/CoordinateAverage.lean).
The remaining transverse mean admits the bounded-field construction.
This yields the [negative Sobolev bound](JabinWang/BiotSavart.lean)
$2(\pi|\alpha|+B)$ when $|R_i|\le B$, as well as potentials for the
centered absolute values used to control ordinary pair integrals.
[Integration by parts for the logarithmic stream](JabinWang/VortexDivergence.lean)
gives distributional incompressibility, including the pole and the seams.

For *α* ≠ 0, [neither component belongs](JabinWang/VortexSquare.lean) to *L*<sup>*p*</sup> for *p* ≥ 2.
There is also [no bounded skew matrix potential](JabinWang/VortexSkew.lean).
Indeed, its independent entry minus $\alpha\log|x|$ would have bounded
weak derivatives and hence a bounded representative. This contradicts
[essential unboundedness of the logarithm](JabinWang/VortexLog.lean).
This distinction explains the role of the general interaction estimate
from Theorem 4 even for a divergence-free velocity.

[**The square-lattice correction**](JabinWang/GreenCR.lean) constructs
*R* satisfying every correction hypothesis, for each pole coefficient
*α*. Write $z=x_1+i x_2$, $L(z)=\pi\cot(\pi z)$ and put

```math
S(z)=\sum_{n\ge1}\big(L(z+ni)+\pi i\big),\qquad
G(z)=L(z)+S(z)-S(-z)+2\pi i\,\mathrm{Im}\,z .
```

[Removing the simple pole](JabinWang/GreenPole.lean) and bounding the
[vertical series](JabinWang/GreenImages.lean) by a geometric majorant
show that $G(z)-1/z$ is smooth near the whole closed square. The
[vertical shift](JabinWang/GreenProfile.lean) changes the meromorphic
part by −2*πi*, canceled by the affine term. The resulting
[velocity](JabinWang/GreenCorrection.lean)
$`\alpha(\mathrm{Im}\,G,\mathrm{Re}\,G)`$ is odd, mean zero,
periodic in both directions and [smooth off the lattice](JabinWang/GreenSquare.lean).
Only the extension of *R* outside the square uses a cutoff. The
Cauchy–Riemann equations give divergence zero and curl −2*πα*
for *R* throughout the square.

The [distributional curl](JabinWang/GreenCurl.lean) of this full kernel is
$2\pi\alpha(\delta_0-1)$. To check the pole, subtract the value of the test
at zero. This [supplies one power of the distance](JabinWang/GreenTest.lean)
and makes each tested singular partial integrable. On almost every
[coordinate section](JabinWang/GreenFlux.lean) the field is smooth, and
the [boundary values cancel](JabinWang/GreenParts.lean). Adding back the
constant identifies the Dirac mass without integrating a nonintegrable
derivative on its own.

The paper uses the same symbol in (3) and the curl formula following it.
With the ordinary planar curl and unit torus, the circulation is
Γ = 2*πα*. Accordingly, `SquareGreen.biot` takes the circulation
as its argument. For any signed *ω* ∈ *L*<sup>*p*</sup>, 1 ≤ *p* ≤ ∞,
[**`SquareGreen.biot_savart_law`**](JabinWang/GreenVelocity.lean) gives
an integrable mean-zero velocity $`u=K_\Gamma*\omega`$ satisfying

```math
\mathrm{div}\,u=0,\qquad
\mathrm{curl}\,u=\Gamma\left(\omega-\int_{\mathbb T^2}\omega\right)
```

in distributions. [The convolution argument](JabinWang/CellL1Convolution.lean)
uses only *L*<sup>1</sup> integrability of each factor, including for the Fubini
step and the bound on the *L*<sup>1</sup> norm of the velocity.

#### The vorticity equation (4)

[**`SquareGreen.Equation4`**](JabinWang/VorticityEquation.lean) tests
$`\partial_t r=\sigma\Delta r-(K_\Gamma*r)\cdot\nabla r`$ against smooth
space-time functions, including the initial pairing. On the Sobolev
slices of Theorem 1, `equation4_iff_functionFlux` proves equivalence
with (2) for *F* = 0 using the ordinary convolution. The conservative
form `VorticityFlux` also works with just first-order regularity.

* [**`theorem1_vorticity` and `theorem1_vorticity_weak`**](JabinWang/Theorem1Vorticity.lean)
  start from (4) and handle the two formulations of the particle
  interaction. The circulation determines the entire kernel.
  In the same file `corollary1_vorticity` constructs the particle family
  from product initial data and proves the closed-time entropy and
  marginal bounds, including convergence for $k=o(N)$.
* [**`theorem2_vorticity`**](JabinWang/Theorem2Vorticity.lean) applies
  Theorem 2 to the same periodic kernel, including the case *σ* = 0.
  Its oddness holds pointwise, and a single geometric constant times
  $|\Gamma|$ bounds each component multiplied by the distance to zero.

**Signed vorticity.** [Adding a constant](JabinWang/SignedVorticity.lean)
preserves (4) in both directions, including [the initial term](JabinWang/VorticityTime.lean).
For signed Sobolev data with integrable initial condition,
`SignedData.normalize` chooses *a* > 0 and *b* so that $v=ar+b$ has unit
initial mass and lower bound *a*. Its circulation parameter is Γ/*a*.
The [velocity is unchanged](JabinWang/VorticityAffine.lean). The
[weak derivatives and their bounds](JabinWang/AffineSobolev.lean)
transform at every finite exponent.

[**`corollary1_signed_vorticity`**](JabinWang/SignedRate.lean) constructs
the product-initialized particle family at equal positive diffusivities.
After undoing the normalization, the [continuous signed representative](JabinWang/SignedTrace.lean)
solves (4) with circulation Γ and preserves its total vorticity.
For every deterministic measurable $|\varphi|\le1$ the
[empirical estimator](JabinWang/VorticityEstimator.lean) satisfies

```math
\mathbb E\left[\left(
  \frac{\mu_N\varphi-b\int\varphi}{a}
  -\int r(t,x)\varphi(x)\,dx
\right)^2\right]\le
\frac{4(C+\log\sqrt{2})}{N a^2}.
```

Here *r* denotes the selected signed representative and *C* is the
entropy constant for the normalized equation. The bound holds for every
$t\in[0,T]$ and every *N* ≥ 1.

#### Vorticity and the velocity equation (5)

[**`Fluid.equation4_iff_5`**](JabinWang/FluidEquivalence.lean)
proves the classical equivalence on [0, *T*], *T* > 0, for smooth periodic
space-time lifts with zero spatial mean. Here the circulation parameter
is one, so $`\omega=\mathrm{curl}\,u`$. Starting instead with a smooth
solution of (5) with zero-mean velocity, `Fluid.Equation5.recover`
recovers the original field from its curl and proves (4).

* [Differentiation under the cell integral](JabinWang/SmoothCellAverage.lean)
  acts on the smooth factor, even when the fixed weight is merely
  integrable. This gives [joint smoothness](JabinWang/FluidVelocity.lean)
  of the induced velocity.
* The [periodic decomposition](JabinWang/FluidHodge.lean) splits a vector
  field into its spatial mean, a gradient and the velocity induced by
  its curl. The mean term explains why the velocity normalization matters.
* Taking the [curl of the momentum residual](JabinWang/FluidMomentum.lean)
  gives the scalar transport equation when the velocity is incompressible.
  The [mean of the residual](JabinWang/FluidMean.lean) vanishes. The
  [pressure](JabinWang/FluidPressure.lean) is constructed explicitly from
  the residual and is unique up to an additive function of time.
  The convention is $+\nabla p$ on the right of (5).

For a smooth periodic scalar field of zero spatial mean on [0, *T*],
[**`Fluid.vorticity_iff_navier_stokes`**](JabinWang/FluidWeak.lean)
allows the distributional formulation of (4) on the left. The
[test argument](JabinWang/FluidTest.lean) pairs the scalar residual
with itself times a smooth time cutoff. Continuity extends the resulting
identity to both endpoints.

[**`Fluid.Equation5.particles`**](JabinWang/FluidParticles.lean) starts
with a smooth periodic solution of (5), zero-mean velocity and *σ* > 0.
It constructs entropy solutions for every *N* ≥ 1, with product initial
density built from $`1+a\mathrm{curl}\,u(0,\cdot)`$ and kernel
circulation 1/*a* for a common *a* > 0. The empirical vorticity has
mean-square error at most *C*/*N* against every measurable test bounded
in absolute value by one, uniformly on [0, *T*].

[**`Fluid.Equation5.particle_estimates`**](JabinWang/FluidEstimator.lean)
uses the same particle laws to compare the empirical velocity
$u^N(x)=N^{-1}\sum_j K_{1/a}(x-X_j)$ with $u(t,x)$. For each
component *i* and the same class of tests,

```math
\mathbb E_{\rho_N(t)}\left|\int_{\mathbb T^2}(u_i^N-u_i(t))\psi\right|^2
\le (1+\|K_{1,i}\|_1)^2 C/N.
```

The [integrated kernel](JabinWang/FluidProbe.lean) gives a bounded,
mean-zero test on the vortex locations. This order of integration
matters because the kernel is singular and the components have infinite
second moment under the uniform law.

[Fluid.Equation5.inviscid_limit](JabinWang/FluidLimit.lean) also
allows a smooth Euler solution. For any positive $\tau_N\to\sigma\ge0$,
[one choice of scale](JabinWang/FluidNormalization.lean) keeps the
normalized reference between 1/2 and 3/2 on the whole interval.
The [bounds for both observables](JabinWang/FluidObservations.lean)
are then proportional to $1/N+|\sigma-\tau_N|$. The theorem constructs
particle laws satisfying these bounds together with the
[joint limit for normalized vorticity](#a-joint-limit-for-periodic-vortex-laws).
Convergence in mean square holds even when the observation time and
unit test depend on *N*. The construction uses a positive diffusion
coefficient at each finite particle count.

[Fluid.pointRisk_product_law](JabinWang/FluidPointRisk.lean) makes
the distinction between tested velocities and pointwise values precise.
For each *N* ≥ 1, component, fixed point and deterministic target,
the unregularized velocity has **infinite** mean squared error at time
zero under the positive product law. This is an extended integral.
[Freezing all but one label](JabinWang/EmpiricalSquare.lean) shows why
averaging finitely many vortices cannot remove the singularity.

#### Uniqueness and stability for smooth solutions of (5)

[Equation4.stability](JabinWang/VortexStability.lean) first applies the
two comparisons from Theorem 2 to smooth positive vorticity densities
of mass one. The following consequences concern given smooth periodic
solutions of (5) on [0, *T*] and allow nonzero spatial means.

* The [velocity mean](JabinWang/FluidMeanConservation.lean) is conserved.
  For mean *m*, the [change of frame](JabinWang/FluidGalilean.lean)
  $u(t,x+tm)-m$ reduces the equation to zero mean. Pressure is translated
  by the same coordinate change.
* [Equation5.unique_of_curl](JabinWang/FluidUniqueness.lean) proves that
  the initial mean and the initial curl up to null sets determine the
  velocity at every time, for every *σ* ≥ 0. The pressure is unique
  up to a function of time. This includes smooth Euler solutions.
* The [maximum principle](JabinWang/FluidMaximum.lean) controls the curl
  by its initial bound *B* even when viscosity vanishes. Thus a common
  *a* > 0 with $aB\le1/2$ keeps both normalized densities between 1/2 and
  3/2. For densities in [*c*, *H*] the [entropy comparison](JabinWang/EntropyQuadratic.lean)
  is $`\|r-s\|_2^2/(2H)\le D(r\mid s)\le\|r-s\|_2^2/(2c)`$.
* With equal means, [Young's inequality](JabinWang/YoungSquare.lean)
  applied to Biot–Savart bounds the squared velocity error by a constant
  times the squared curl error. The [periodic div-curl identity](JabinWang/FluidDirichlet.lean)
  identifies the squared gradient error exactly with the squared curl error.

Fix the second solution *v* at viscosity *σ*. For the first solution
*u* at viscosity *τ*, put $`E_0=\|\mathrm{curl}(u_0-v_0)\|_2^2`$.
Assume the same initial mean and the common initial curl bound *B*.
[Equation5.h1_stability](JabinWang/FluidViscosityLimit.lean) gives
```math
 \|u_t-v_t\|_{H^1}^2\le C(E_0+|\sigma-\tau|).
```
For *τ* > 0 the same constant also gives
```math
 \|u_t-v_t\|_{H^1}^2\le C\left(E_0+\frac{(\sigma-\tau)^2}{4\tau}t\right).
```
The constant is chosen before *u* and *τ*. The quadratic error vanishes
when both viscosities are zero. With a common initial velocity and an Euler
target the **squared** *H*<sup>1</sup> error is *O*(*τt*). The theorem proves
stability and convergence given the smooth flows. It does not construct
the smooth solutions of (5). A [translating Taylor–Green vortex](Checks/TranslatedVortex.lean)
checks these statements for any prescribed mean velocity.

#### A decaying Taylor–Green vortex

[**`TaylorGreen.equation5`**](JabinWang/TaylorGreenPressure.lean)
checks (5) for a nonconstant pressure. Put *k* = 2*π*,
$A=e^{-2k^2\sigma t}$, $s_i=\sin(kx_i)$ and $c_i=\cos(kx_i)$.
With the pressure sign of (5), the solution is

```math
u=A(s_1c_2,-c_1s_2),\qquad
p=\tfrac12 A^2(s_1^2s_2^2-c_1^2c_2^2),\qquad
\omega=2kAs_1s_2.
```

The [four modes](JabinWang/TaylorGreenProfiles.lean) give
$\partial_t u=\sigma\Delta u$ and $(u\cdot\nabla)u=\nabla p$ separately.
The [velocity](JabinWang/TaylorGreenVelocity.lean) is incompressible,
has zero spatial mean and agrees with the convolution of the periodic
Biot–Savart kernel with *ω*. The pressure equals the normalized
pressure reconstructed from the momentum residual.

For *σ* ≥ 0 the [probability density](JabinWang/TaylorGreenDensity.lean)
$r=1+\omega/(8\pi)$ takes values in $[1/2,3/2]$ on *t* ≥ 0.
It has mass one and solves (4) with circulation 8*π*. At the center
$(1/4,1/4)$ its value [decreases strictly](JabinWang/TaylorGreenDecay.lean)
for positive viscosity. At zero viscosity the whole profile is stationary.

[**`TaylorGreen.particles`**](JabinWang/TaylorGreenParticles.lean)
constructs a particle family for every *σ*, *T* > 0 and every *N* ≥ 1.
The same laws satisfy the entropy, marginal, vorticity and velocity
estimates against the explicit profiles on [0, *T*]. The bounds include
$O(1/N)$ mean-square errors for bounded tests of both fields and
convergence of all marginals of order *o*(*N*).

The inverse-particle order is attained at the initial time. The
[product variance identity](JabinWang/EmpiricalVariance.lean) gives
the variance of a bounded test divided by *N*. For *s*<sub>1</sub>*s*<sub>2</sub>, the
[exact empirical error](JabinWang/TaylorGreenVariance.lean) is
$15/(64N)$. Undoing the normalization gives the vorticity error
$`(8\pi)^2\,15/(64N)`$. For the first component of the velocity tested
against *s*<sub>1</sub>*c*<sub>2</sub>, a quarter-period translation of the vorticity gives
[exact mean squared error](JabinWang/TaylorGreenVelocityRisk.lean)
$15/(16N)$. All these identities refer to the same initial particle law.

#### A quadratic viscosity error including the Euler limit

[TaylorGreen.quadratic_entropy](JabinWang/TaylorGreenQuadratic.lean)
compares particle solutions of viscosity *τ* > 0 with **any**
Taylor–Green reference of viscosity *σ* ≥ 0. For a single growth
exponent *L* ≥ 0 independent of $N,T,\sigma,\tau$ it gives

```math
\sup_{0\le t\le T}H_N(\rho_N(t)\mid r_\sigma(t)^{\otimes N})
\le \frac{2(e^{LT}-1)}{N}+2(k^2 T)^2(\sigma-\tau)^2.
```

[Uniform spatial estimates](JabinWang/TaylorGreenUniform.lean) use
the amplitude as a parameter on [0, 1]. The [matching comparison](JabinWang/TaylorGreenMatching.lean)
first applies Theorem 2 at equal diffusivity and retains the finite
entropy shift. To change reference, [particleKL_change](JabinWang/ParticleKLChange.lean)
uses the product of the one-particle density proportional to *q*<sup>2</sup>/*r*.
If *q*, *r* are bounded probability densities bounded below by *c* > 0
and $|q-r|\le D$, the normalized entropy relative to $r^{\otimes N}$
is at most twice that relative to $q^{\otimes N}$ plus *D*<sup>2</sup>/*c*.

[TaylorGreen.approximate_all](JabinWang/TaylorGreenLimit.lean) constructs
one particle family before the target viscosity is chosen. For every
positive $\tau_N\to\sigma\ge0$, the joint limit uses
$\delta_N=1/N+(\sigma-\tau_N)^2$ for the entropy, empirical risk and
tested velocity and vorticity errors. Marginal orders can grow subject
to $m_N\delta_N\to0$.

The converse holds for this interacting example. The [single-label
inequality](JabinWang/LabelObservation.lean) applies (12) to the first
marginal. The [exact Fourier moment](JabinWang/TaylorGreenMoment.lean)
of *s*<sub>1</sub>*s*<sub>2</sub> is $e^{-2 k^2\sigma t}/8$. Comparing this signal for the
two reference viscosities gives an [inverse estimate](JabinWang/TaylorGreenInverse.lean)
for the same correlated particle law.

For *T* > 0 and fixed *σ* ≥ 0, take **any** sequence of these
product-initialized particle solutions with *τ*<sub>*N*</sub> > 0. Then

* [Entropy convergence](JabinWang/TaylorGreenCriterion.lean) at *T* or
  uniformly on [0, *T*] is equivalent to *τ*<sub>*N*</sub> → *σ*.
* [The rate criterion](JabinWang/TaylorGreenRates.lean) holds for every
  *δ*<sub>*N*</sub> → 0 eventually at least 1/*N*. Either entropy is
  *O*(*δ*<sub>*N*</sub>) exactly when $(\tau_N-\sigma)^2=O(\delta_N)$.
  In particular, $O(1/N)$ holds exactly when
  $|\tau_N-\sigma|=O(1/\sqrt N)$.

#### How many labels can detect the viscosity difference?

For *m*<sub>*N*</sub> ≥ 1 with $m_N/N\to0$, the [marginal criterion](JabinWang/TaylorGreenMarginalLimit.lean)
characterizes convergence to the target products. The *L*<sup>1</sup> error at *T*
or uniformly on [0, *T*] tends to zero if and only if
$m_N(\sigma-\tau_N)^2\to0$. If *τ*<sub>*N*</sub> → *σ* but this weighted
quantity tends to infinity, both errors tend to **two**, their maximum.

The [product separation inequality](JabinWang/ProductAffinity.lean)
uses a measurable test bounded by one. If its means under *q* and *r*
differ by *D*, the *L*<sup>1</sup> distance between the two products of order
*m* is at least $2(1-e^{-mD^2/8})$. The proof bounds the Hellinger
affinity and uses its multiplicativity. The [matching marginals](JabinWang/TaylorGreenMarginals.lean)
approximate the products at viscosity *τ*<sub>*N*</sub>. The [inverse
estimate](JabinWang/TaylorGreenMarginalCost.lean) then relates the
weighted Fourier signal to the viscosity gap.

[Examples/TaylorGreen.lean](Examples/TaylorGreen.lean) sets
*σ* = 0 and $m_N=\lfloor\sqrt N\rfloor$. With $\tau_N=m_N^{-1/4}$
the normalized entropy and every fixed marginal error vanish, yet
the error at order *m*<sub>*N*</sub> tends to two. With $\tau_N=N^{-1/2}$ the same
growing marginal converges.

#### A localized vortex with external shear

The [localized example](JabinWang/VortexCutoff.lean) keeps the singular
velocity on the disk of radius 1/4 and vanishes near the faces.
Its [periodic extension is smooth off the integer lattice](JabinWang/VortexSmooth.lean).
This example tests the singularity in (3) without imposing a Green
function equation. A [moving heat profile](Checks/VortexHeat.lean)
has a [strictly positive induced horizontal velocity](Checks/VortexMoment.lean)
at a quarter period. With a uniform particle law and an external shear
outside *L*<sup>2</sup>, both formulations give the relative entropy bound at every
time on the closed interval.

#### A bounded gradient potential without a Lipschitz representative

[**`LogSine.counterexample`**](JabinWang/LogSineGradient.lean) checks
the necessity claim in the gradient-flow paragraph of Section 1.3.
Both negative Sobolev hypotheses hold for a gradient whose potential
has no Lipschitz periodic representative. Thus Lipschitz regularity is
sufficient here, and the proposed converse fails in dimension two.

On the centered square put $L(x)=\log |x|$, *k* = 2*π* and
$\psi(x)=L(x)\sin(kx_1)$, with the value zero at the origin.
The [potential](JabinWang/LogSinePotential.lean) is bounded. Its weak
gradient is $A+kL\cos(kx_1)e_1$, where
$A=\sin(kx_1)\nabla L$ is bounded. If the horizontal component were
essentially bounded, then both $L\sin(kx_1)$ and $L\cos(kx_1)$ would be
essentially bounded, contradicting the unboundedness of *L*.

For the divergence, the [horizontal derivative](JabinWang/LogSineLaplacian.lean)
of $L\cos(kx_1)$ has zero mean and uniformly bounded absolute integrals
along vertical lines. The coordinate construction supplies a bounded
potential for this term. The identities use the [weak product
rule](JabinWang/PeriodicProductRule.lean) on the torus, including the
seams. [A particle application](Checks/LogSineChaos.lean) starts from
uniform product data with positive viscosity. It gives the $O(1/N)$
entropy estimate and convergence of all marginals of order *o*(*N*).

#### The Patlak–Keller–Segel obstruction

[**`KellerSegel.obstruction`**](JabinWang/KellerSegelDivergence.lean)
separates the two hypotheses on the interaction in Theorem 1. On the
centered square let $K(x)=\alpha x/|x|^2+R(x)$ for a bounded periodic
remainder *R*. A zero-mean *R* gives
$K\in\dot W^{-1,\infty}$ by the [coordinate estimates](JabinWang/KellerSegel.lean).
For every such bounded remainder, even without the mean condition,

```math
\mathrm{div}\,K\in\dot W^{-1,\infty}\quad\Longleftrightarrow\quad
\alpha=0.
```

Rotating the square-lattice field clockwise gives the canonical example
with divergence $2\pi\alpha(\delta_0-1)$. Changing the remainder alters
this by the divergence of a bounded field. For *α* ≠ 0 the full
divergence also has no integrable density.

[Concentrating periodic tests](JabinWang/PeriodicConcentration.lean)
equal one at the origin and have integrated gradient of order *r*<sup>*d*−1</sup>.
Thus every bounded divergence potential gives a pairing tending to zero
as *r* ↓ 0 in dimension *d* > 1. The same tests [recover the atom
of a weighted measure](JabinWang/DiracObstruction.lean) at the origin.
In particular an integrable density cannot compensate a nonzero Dirac mass.

### Proposition 2 and weak Ld kernels

[**`proposition2`**](JabinWang/Proposition2.lean) proves that on the unit
torus in dimension *d* > 1, a zero-mean kernel in *L*<sup>*d*, ∞</sup> belongs to
$\dot W^{-1,\infty}$. The input is the componentwise bound
$`\mu\{|K_i|\ge t\}\le (B/t)^d`$ for every *t* > 0. The scale *B* can be
any positive upper bound. The result also applies to the centered
part of an arbitrary scalar or vector field and to centered absolute
values.

For $q=d/(d-1)$ the [layer-cake argument](JabinWang/LorentzDistribution.lean)
gives $\int_S|K_i|\le q B\mu(S)^{1/q}$ on any measurable set *S*.
The proof then uses only the following estimates and constructions.

1. [Integration along coordinate lines](JabinWang/GridLine.lean) and
   Mathlib's product inequality bound the [volume of a level set](JabinWang/GridLevel.lean)
   by the cost of a smooth periodic test.
2. [Disjoint derivative bands](JabinWang/LevelSums.lean) give a uniform
   bound on the [sum of variations](JabinWang/LevelCosts.lean) of smooth
   cutoffs. The [staircase estimate](JabinWang/LorentzPairing.lean) passes
   to the limit as the mesh tends to zero.
3. A [Poincaré estimate](JabinWang/TorusPoincare.lean) removes the
   lower-order term. The dual criterion for Definition 1 produces the
   potential. Its entrywise bound is $qB(2+C)$, with *C* bounding the
   derivative of a [fixed smooth step](JabinWang/LevelStep.lean).

The strong *L*<sup>*d*</sup> [implication](JabinWang/StrongLd.lean) accepts almost
everywhere measurable representatives. The [inverse-distance implication](JabinWang/InverseDistance.lean)
uses the flat torus maximum metric. A bound $`|K_i(x)|\,\mathrm{dist}(x,0)\le C`$
almost everywhere gives weak scale 2*C* for *C* > 0. No value at the pole
enters the estimate.

[**`theorem1_weak_ld`**](JabinWang/Theorem1Lorentz.lean) takes this tail
condition on the velocity and the original negative Sobolev hypothesis
on its divergence. When both have weak *L*<sup>*d*</sup> densities, the
[distributional identity](JabinWang/LorentzKernel.lean) implies the zero
mean of the divergence. In this case `theorem1_lorentz` and
`theorem1_lorentz_functions` supply the two forms of the entropy estimate.
For finite initial entropy `lorentz_entropy_iff` also identifies their
solution hypotheses.

The [vortex check](Checks/LorentzVortex.lean) uses the weak *L*<sup>2</sup>
estimate even though the velocity has no second moment. In the
[compressible example](Checks/LorentzCompression.lean) the horizontal
component and the divergence are both outside *L*<sup>2</sup>. In dimension one
the [periodic reciprocal](Checks/LorentzEndpoint.lean) has a weak *L*<sup>1</sup>
tail and infinite absolute integral, illustrating why the integrability
step requires *d* > 1.

### Particle interactions in equations (6) and (8)

The [space-time entropy solution](JabinWang/Theorem1Particle.lean)
specifies the particle law before a reference solution or a potential
decomposition is chosen. The [entropy data](JabinWang/KernelSolution.lean)
include a [weak spatial gradient](JabinWang/JointGradient.lean) on the
configuration space, [finite Fisher information](JabinWang/JointFisher.lean)
and the entropy inequality for almost every endpoint.

For a scalar distribution *D* on the torus, write *D*<sub>*n*</sub> for its
[regularization](JabinWang/RegularizedKernel.lean) against a periodized
reflected bump. For a law *μ* on time and configuration space and a
weight *b*, the [pair action](JabinWang/PairAction.lean) at particle *i* is

```math
\lim_{n\to\infty}\frac1N\sum_{\ell\ne i}
  \int b(s,X)\,D_n(x_i-x_\ell)\,d\mu(s,X).
```

The drift uses *D* = *K*<sub>*a*</sub> and $b=\partial_{i,a}\varphi$. The entropy
inequality uses $`D=\mathrm{div}\,K`$ and *b* = 1. For a bounded periodic
function this [recovers the ordinary pair sum](JabinWang/FunctionKernel.lean)
regardless of the value at the origin. [Regression tests](Checks/Particles.lean)
give zero for one particle, $(N-1)/N$ for a constant unit kernel with
unit weight under a probability law with absolutely continuous pair
displacements, and zero interaction contribution to entropy production
for the zero kernel.

For an **unbounded** periodic *L*<sup>1</sup> component *k* of either distribution,
[`KernelDensity.tendsto_pairRow`](JabinWang/IntegrableKernel.lean)
identifies the same limit with the ordinary integral whenever the
weighted products $b(s,X)k(x_i-x_\ell)$ are integrable for *i* ≠ *ℓ*
and the relative-coordinate derivative identities hold. The proof
pushes the signed weight onto the torus to obtain a
*W*<sup>1, 1</sup> [density](JabinWang/TorusWeight.lean) *p*. At each scale,
[symmetry](JabinWang/TorusMollifier.lean) moves the mollifier onto *p*.
[Integration by parts](JabinWang/TorusClip.lean) identifies the limit
with $\int p k$ by smoothing at a fixed truncation level and then
removing the truncation. This avoids assuming a uniform bound on *p*
or on the regularizations of *k*.

The proof establishes convergence for the weights and laws used in
the entropy argument.

1. Distinct particle coordinates [avoid null sets of displacements](JabinWang/RelativePosition.lean).
   This allows [dominated convergence](JabinWang/RegularizedRows.lean)
   for each bounded potential after the self-interaction has been removed.
2. At positive scale write $K_a=U_a+\sum_j\partial_j W_{aj}$. The
   [relative-position identity](JabinWang/RelativeScore.lean) moves
   $\partial_j$ onto the weighted density. For the drift this gives
   $u_{ij}\partial_{i,a}\varphi+\partial_{i,j}\partial_{i,a}\varphi$
   under the particle law, where *u*<sub>*i*</sub> is the score. For the divergence
   it gives just *u*<sub>*ij*</sub>. Both derivative terms enter with a minus sign.
3. [Time disintegration](JabinWang/DriftTime.lean) identifies the drift
   on each good initial interval with the time integral of its slice
   actions. The [joint space-time equation](JabinWang/SpaceTimeParticle.lean)
   applies to a smooth periodic function of time and all positions,
   with a scalar cutoff vanishing at *T*. Static tests give the joint
   equation and [moving sums](JabinWang/MovingBalance.lean) give the
   one-body balance with the initial pairing.
4. For these two test families, [equivalence with the equations in
   bounded potentials](JabinWang/KernelSolution.lean) proves independence
   of the split. To [center the equation](JabinWang/CenterSolution.lean),
   the vector averages cancel directly. For the matrix average,
   [weighted convolution duality](JabinWang/WeightedConvolution.lean)
   moves the derivative from the reference density to the weighted
   particle test. The resulting terms [cancel the mean velocity](JabinWang/Centering.lean).

### An unbounded function kernel

Take $`u(y)=\{y\}^{-1/2}`$ away from the integers and give it value zero
at the integers. On the two-dimensional torus, set

```math
F(x)=(u(x_2),0), \qquad K(x)=\left(u(x_2)-\int_0^1 u(y)\,dy,0\right).
```

Both fields are integrable, both lie outside *L*<sup>2</sup>, and both divergences
vanish. The [circle primitive](JabinWang/CirclePrimitive.lean) integrates
the centered profile. Its [lift to one coordinate](JabinWang/CoordinatePrimitive.lean)
gives a bounded potential for *K* and for each centered absolute component.
The [shear construction](JabinWang/ShearInteraction.lean) works for any
periodic *L*<sup>1</sup> profile in two distinct coordinate directions, in any
dimension at least two. The [inverse-square-root test](Checks/UnboundedInteraction.lean)
verifies the ordinary weak equations and applies `theorem1_functions`
to uniform laws for every *N* > 0. Only differences of distinct particles
enter the interaction.

### A singular line interaction

On the two-dimensional torus consider the [horizontal interaction](Checks/LineKernel.lean)

```math
K=(dx_1\otimes\delta_0-dx_1\,dx_2,0).
```

Its divergence is zero. The vertical derivative of the periodic sawtooth
gives the first component. Smooth [cosine peaks](Checks/LineSingular.lean)
remain one on the line and converge to zero almost everywhere in the
cell. They rule out every *L*<sup>1</sup> density for *K*. Their variation is at
most two, which gives the matching [lower bound](Checks/LineNorm.lean)
for the norm, so *k* = 1/2.

More generally, a [distributionally divergence-free interaction](JabinWang/DivergenceFreeKernel.lean)
in Definition 1 admits a split with zero vector potential. Under the
uniform law, [freezing the other particles](Checks/Uniform/Interaction.lean)
reduces each off-diagonal test to a translated double divergence.
This gives an [entropy solution](Checks/Uniform/Singular.lean) for every
particle number. The [application of Theorem 1](Checks/SingularTheorem.lean)
combines the line interaction with an external shear outside *L*<sup>2</sup>.
For equal diffusivities the bound becomes $e^{3Mt/4}/N$.

### External divergence and the particle current

[`BoundedDivergence`](JabinWang/DivergenceSize.lean) uses a periodic lift of
the divergence in *L*<sup>∞</sup> on the unit cell. Countably many translations
give the same bound on the cover. In the resulting
[`DistributionalDivergence`](JabinWang/ExternalTests.lean) hypothesis,
$`f=\mathrm{div}\,F`$ has essential bound *D* and the weak identity
$\int f\varphi=-\int F\cdot\nabla\varphi$ uses finite Lebesgue integrals.
Lean assigns zero to the integral of a nonintegrable function. An equality
of integral values alone would therefore allow spurious weak solutions.

The [external current](JabinWang/ExternalCurrent.lean) in (6) acts by
integration of
```math
\rho_N(q,X)\,\eta(q)\sum_i F(x_i)\cdot\nabla_i\varphi(X)
```
for smooth periodic configuration tests and smooth *η* with $\eta(T)=0$.
Taking $\eta(q)=T-q$ gives an integrable action up to every *s* < *T*.
Testing with $\varphi(X)=\psi(x_i)$ isolates a single particle.
Adding the bounded mean velocity gives the
[regular current](JabinWang/RegularCurrent.lean) for $`V=F+K*r`$ in
the centered [distributional formulation](JabinWang/Theorem1Distributional.lean).

Use $\psi(x)=\sin(2\pi x_j)$ and $\psi(x)=\cos(2\pi x_j)$.
Multiplying their drift actions by $\cos(2\pi x_j)$ and $-\sin(2\pi x_j)$
and adding gives 2*πF*<sub>*j*</sub>. These finitely many tests recover the
*L*<sup>1</sup> estimates both on the cell and under each time-position marginal.
The resulting [spatial bound](JabinWang/DriftEnvelope.lean)
$|V(q,x)|\le |F(x)|+C$ holds at almost every time. Neither its size nor
a norm of *F* occurs in the entropy estimate.

The [singular shear check](Checks/Drift/Shear.lean) uses
$F(x,y)=(u(y),0)$ with $`u(y)=\{y\}^{-1/2}`$ off the integers and zero
at integers. The [profile](Checks/Drift/SingularProfile.lean) is integrable
and has infinite second moment. The [weak divergence](Checks/Drift/ShearField.lean)
vanishes. Under the [uniform particle law](Checks/Drift/UniformCurrent.lean)
the weak current is finite for every particle count, while every lifted
velocity fails the earlier square-integrability condition. The
[entropy solution test](Checks/Uniform/Law.lean) uses this same field
with zero interaction and verifies every hypothesis of the particle
equation for the uniform product law.

#### External fields that act on densities with integrable derivatives

For an integrable scalar function *k* on the torus the following
conditions are [equivalent](JabinWang/AbsoluteMultiplier.lean).

1. $|k|-\int |k|$ is the divergence of a bounded periodic vector field.
2. There is a constant *C* such that every smooth periodic test satisfies
```math
\int |k\varphi| \le C\left(\int|\varphi|+\sum_j\int|\partial_j\varphi|\right).
```

To prove the second condition, test the first with
the [smooth approximation](JabinWang/SmoothMagnitude.lean) $\sqrt{\varphi^2+\delta^2}$ and
send *δ* to zero. In the other direction, Poincaré and the
dual characterization of Definition 1 give bounded potentials for
both $k-\int k$ and $|k|-\int |k|$. These
[multipliers](JabinWang/TorusMultiplier.lean) are stable under finite
sums and domination in absolute value. This includes weak *L*<sup>*d*</sup> fields
for *d* > 1 and arbitrary *L*<sup>1</sup> profiles in a single coordinate. For
an orthonormal basis and a field with bounded distributional divergence,
the [componentwise condition](JabinWang/FieldMultiplier.lean) is
equivalent to the first condition on $|F|$ alone.

For a finite-cost density *p* with weak gradient *w*, an observed
particle *i*, a moving test *b* and $`k=\int k+\mathrm{div}\,V`$,
the [weak action](JabinWang/ExistenceMultiplier.lean) is
```math
\int p b\, k(x_i)=\left(\int k\right)\int p b
-\sum_j\int (p\,\partial_{ij} b+w_{ij} b)V_j(x_i).
```
The left side exists as an ordinary absolute integral. The proof uses
[weighted images](JabinWang/MultiplierAction.lean) and the vacuum
condition for finite Fisher information. The [right side](JabinWang/ExistenceSiteForm.lean)
involves only bounded coefficients acting on *p*, *w* on the finite
time slab. This criterion concerns constructing the law and extending
the current through the endpoint. Theorem 1 for a given Definition 2
solution does not assume it.

#### Why bounded divergence alone does not give existence

The [nonexistence theorem](JabinWang/ShearNonexistence.lean) concerns
the distinction between constructing a solution and estimating one.
Write a position as $(x,y)\in\mathbb T\times\mathbb T^m$ with *m* > 2,
and let *R*(*y*) denote the periodic sup distance to the center of the
transverse cell. Up to values at the pole, take
```math
F(x,y)=t R(y)^{-a} e_0,\qquad
p_N=\frac{1}{N}\sum_{i=1}^N\frac{R(y_i)^{-b}}{\int R^{-b}},
\qquad t>0,\quad 2<a,b<m.
```
The [field](JabinWang/ShearField.lean) has divergence zero. The
[initial densities](JabinWang/ShearInitial.lean) are exchangeable,
with uniformly bounded total entropy and $H_N(0)\le C/N$ relative
to the constant reference. If $a+b\ge m+2$, **no probability density
solves (6)** with these data and finite weak drift actions, even on
an arbitrarily short positive interval. The interaction can be zero
or any distribution acting only in the longitudinal direction.

For the proof, a test at one label depending only on *y*<sub>*i*</sub> eliminates
both drift terms, leaving a [transverse heat identity](JabinWang/ShearWeak.lean).
Let *χ*<sub>*r*</sub> be a [smooth periodic cutoff](JabinWang/ShearCutoff.lean)
of mass *c*<sub>*m*</sub>*r*<sup>*m*</sup> supported within distance *r*/4 of the pole. The
weak equation gives a finite speed integral on a positive time prefix.
This dominates the [rescaled heat operator](JabinWang/ShearHeatBound.lean)
and forces the [necessary initial trace condition](JabinWang/ShearTrace.lean)
```math
r^{2-a}\int p_N\chi_r(y_i)\longrightarrow 0.
```
The [lower bound](JabinWang/ShearObstruction.lean) stays positive even
at equality. This argument requires no use of (8). For every
$0<q<m/2$, [`small_counterexample`](JabinWang/ShearNonexistence.lean)
chooses exponents on the critical line with *aq* < *m*, and scales the
*L*<sup>*q*</sup> norm of the drift below any prescribed positive tolerance.

In the [four-dimensional check](Checks/ShearBoundary.lean) both
exponents equal 5/2. With *K* = 0 the constant reference solves (2),
and the uniform particle law solves (6), satisfies (8) and realizes
Theorem 1 for exactly this field. The obstruction concerns the changed
initial law. It does not apply to weak formulations that replace the
Lebesgue drift action in (6) by a renormalized pairing.

#### The sharp existence threshold for parallel shears

For the same data, with *m* > 2, $0\le a,b<m$ and positive viscosity,
[**`Shear.existence_iff`**](JabinWang/ShearTheorem1.lean) proves
```math
\begin{aligned}
\text{finite speed moment at time zero} &\;\Longleftrightarrow\; a+b < m,\\[2pt]
\text{probability solution of (6) on }[0,T] &\;\Longleftrightarrow\; a+b < m+2,\\[2pt]
\text{entropy solution of Definition 2 on }[0,T] &\;\Longleftrightarrow\; a+b < m+2.
\end{aligned}
```
The [first line](JabinWang/ShearInitialMoment.lean) holds at every
label. In the last two lines the interaction can be any divergence-free
kernel in the negative Sobolev class acting only in the longitudinal
direction. For fixed initial data and viscosity, a single transverse
heat evolution gives all the solutions in the admissible range.
[**`Shear.theorem1`**](JabinWang/ShearTheorem1.lean) constructs
it with the closed particle equation, exact entropy balance and
[Theorem 1 with uniform reference](JabinWang/UniformReference.lean).
Every entropy solution has the same strong traces and weak gradient.
The maximal normalized entropy is exactly its initial value.

There is an [initial moment criterion](JabinWang/ShearWellPosed.lean)
for general finite-entropy data uniform in the omitted coordinates.
For 2 < *a* < *m* and speed comparable to *R*<sup>−*a*</sup> up to constants and
bounded errors, it is necessary and sufficient that
```math
\int p_N(X)\,R(y_i)^{2-a}\,dX<\infty
\quad\text{for every }i.
```
[Necessity](JabinWang/ShearNecessity.lean) uses only (6) and
probability data, even without uniformity in the omitted coordinates.
For sufficiency, set $Q(y)=\sum_j(1+\cos(2\pi y_j))$,
$s=(a-2)/2$ and $V_\delta=(\delta+Q)^{-s}$. The
[calculation of the source](JabinWang/ShearSource.lean) gives
```math
(2\pi)^2s(m-a)(\delta+Q)^{-s-1}
\le (2\pi)^2sV_\delta-\Delta V_\delta.
```
Testing with $`e^{-\sigma_N(2\pi)^2s\,t}V_\delta`$ and taking
*δ* ↓ 0 gives the [two-power gain](JabinWang/ShearGain.lean)
on the whole interval. For *a* ≤ 2 the power data allow a slightly
larger target exponent.

The [four-dimensional check](Checks/ShearSharp.lean) keeps *a* = 5/2.
The initial speed diverges for *b* ≥ 1/2. At *b* = 2 the solution
realizes Theorem 1 and has a finite space-time current. At *b* = 5/2
even (6) fails for the same field and interaction.

#### A test on the initial marginals for general shear speeds

Let *p*<sub>*i*</sub> be the initial marginal of *y*<sub>*i*</sub>, and let *g* be any
measurable integrable periodic speed. For a parallel interaction,
[the weak equation](JabinWang/ShearDecay.lean) determines every
transverse Fourier coefficient at almost every time. In particular
the time-integrated law of *y*<sub>*i*</sub> is the
[explicit measure](JabinWang/ShearHeatMeasure.lean)
```math
\nu_{i,\sigma_N,T}(dy)=
\left(\int_0^T (e^{\sigma_N t\Delta}p_i)(y)\,dt\right)dy.
```
[Fourier reconstruction](JabinWang/ShearAdmissible.lean) identifies
this measure for any probability solution of (6), independently of
the longitudinal motion. The construction uses the absolutely
convergent heat series at every positive time. A
[uniform bound away from zero](JabinWang/ShearSmoothing.lean) extends
the external current to the [closed time interval](JabinWang/ShearTerminal.lean).

Thus (6) requires
$`\int |g|\,d\nu_{i,1,1}<\infty`$ at every label *i*.
[**`Shear.admissible_iff`**](JabinWang/ShearUnitTime.lean)
shows that any positive viscosity and any finite positive horizon
give the same criterion. For initial data uniform in the omitted
coordinates and a divergence-free parallel interaction,
[**`Shear.lifted_iff`**](JabinWang/ShearAdmissible.lean)
also proves sufficiency using the transverse heat solution above.
The [four-dimensional test](Checks/ShearExposure.lean) recovers
*b* < 5/2 directly for the heat integral.

#### Existence with arbitrary longitudinal dependence

[**`Shear.criterion`**](JabinWang/ShearEquivalence.lean) proves the
equivalence below for any joint probability density of finite
entropy. The particle count, viscosity and horizon are positive.
The kernel is parallel, with $`K,\mathrm{div}\,K\in\dot W^{-1,\infty}`$.
The external field has the form $F(x,y)=g(y)e_0$ with zero weak
divergence. [The divergence tests](JabinWang/ShearSpeed.lean) already
give the required measurability, periodicity and integrability of *g*.

* $`\int |g|\,d\nu_{i,1,1}<\infty`$ for each label.
* Equation (6) admits a probability solution with the given initial law.
* Definition 2 admits an entropy solution with that initial law.
* A [closed-interval solution](JabinWang/ShearGlobal.lean) realizes
  Proposition 1 and Theorem 1, has integrable external current up to
  the terminal time and retains exchangeability at every time for
  exchangeable initial data. The same solution works for all regular
  reference solutions in Theorem 1, including the uniform reference.

The construction uses the speeds $g\mathbf{1}_{|g|<n}$.
[All the approximating equations](JabinWang/ShearTruncations.lean)
have the same entropy production and transverse occupation measures.
[Weak compactness](JabinWang/ExistenceSystemLimit.lean) gives a limit
with the entropy inequality. The [external current](JabinWang/ShearAdvection.lean)
converges by the projected integral estimate. The
[remaining residual](JabinWang/ShearResidual.lean) includes the
singular interaction and is a fixed weakly continuous observable.
This gives the [limiting equation](JabinWang/ShearEntropy.lean).
The proof gives uniqueness of the transverse marginals almost everywhere
in time. It leaves uniqueness of the full density open in this generality.

For 2 < *a* < *m* the [two-power criterion](JabinWang/ShearPowerCriterion.lean)
above now applies to arbitrary joint data. A
[longitudinal modulation](JabinWang/ShearModulatedMarginal.lean)
multiplies the bias of the randomly selected particle by
$1+\tfrac12\cos(2\pi x)$. Every label has longitudinal cosine moment
$1/(4N)$, and all transverse marginals are unchanged. Thus the
[sharp threshold](JabinWang/ShearTiltedThreshold.lean) is still
$a+b<m+2$. In the [four-dimensional example](Checks/ShearGeneral.lean),
$K=\cos(2\pi x)e_0$ has [nonzero divergence](Checks/ShearCompressible.lean)
and *a* = 5/2. At *b* = 2 the initial speed has infinite expectation but a
solution exists. At *b* = 5/2 there is no probability solution of (6).

#### Critical powers and the dimension threshold

[**`Shear.dimension_iff`**](JabinWang/ShearDimension.lean)
fixes any admissible parallel interaction, *N* ≥ 1, positive
diffusivity and positive horizon. The following are equivalent.

* The spatial dimension *d* = *m*+1 is at most three.
* Every shear with bounded distributional divergence zero and every
  finite-entropy initial law admit a Proposition 1 solution with the
  estimates of Theorem 1.
* For any fixed *ε* > 0, every such shear with
  $`\|F\|_1<\varepsilon`$ and every finite-entropy initial law admit
  a probability solution of (6).

For *m* > 2, suppose the speed is bounded above and below up to
multiplicative and additive constants by *r*<sup>−*a*</sup> with *a* < *m*.
[**`Shear.universal_iff`**](JabinWang/ShearUniversal.lean)
proves solvability for *all* finite-entropy initial laws exactly when
*a* ≤ 2. At *a* = 2 [the occupation estimate](JabinWang/ShearInverseSquare.lean)
uses the initial entropy alone. For *a* > 2 the individual law still
has the exact moment criterion above.

The proof uses [translated logarithmic tests](JabinWang/ShearLogBarrier.lean)
with $S(y)=\sum_j(1+\cos(2\pi y_j))$ and
$V_\delta=\log((1+2m)/(\delta+S))$, 0 < *δ* ≤ 1.
The [entropy inequality](JabinWang/ShearLogEntropy.lean) controls
every translate uniformly since $\exp(V_\delta/2)$ is bounded by an
integrable inverse distance for *m* ≥ 2. The [Laplacian estimate](JabinWang/ShearLogBudget.lean)
retains both $(m-2)/(\delta+S)$ and $2\delta/(\delta+S)^2$.
The second term bounds the [occupation of every ball](JabinWang/ShearVisitBall.lean)
by *Cr*<sup>2</sup>. For *m* = 2, [measure differentiation](JabinWang/ShearBallDensity.lean)
therefore gives a bounded occupation density and [integrable current](JabinWang/ShearPlanar.lean)
for every integrable transverse speed. For *m* ≤ 1 a
[one-coordinate primitive](JabinWang/ShearLowDimension.lean) suffices.

[Checks in dimensions three and four](Checks/ShearCritical.lean)
cover infinite initial mean speed in dimension three and distinguish
the powers 2 and 5/2 for a fixed compressible interaction in
dimension four.

#### Sharp multiplier condition for shears

[**`Shear.field_multiplier_iff`**](JabinWang/ShearMultiplier.lean)
treats a measurable transverse speed comparable to *r*<sup>−*a*</sup> up to
additive and multiplicative constants, with $m=d-1\ge1$. The external
*W*<sup>1, 1</sup> multiplier condition holds precisely for *a* < *m* and *a* ≤ 1.
For *m* ≥ 2 the range 1 < *a* ≤ 2, *a* < *m*, therefore gives universal
solvability for parallel interactions beyond the multiplier condition.

The [slice argument](JabinWang/ShearSliceMultiplier.lean) identifies
the full multiplier condition with the scalar one on the transverse
torus. The same bound works in both directions. In transverse
dimensions *m* ≥ 2, [the tail of the inverse distance](JabinWang/ShearPowerLorentz.lean)
gives the weak *L*<sup>*m*</sup> estimate at *a* = 1. Conversely, every measurable
multiplier *g* satisfies
$\int |g|r^{-b}<\infty$ for $0\le b<m-1$. The proof controls
[the first derivatives](JabinWang/ShearBarrierGradient.lean) of
$(\delta+S)^{-b/2}$ uniformly in *L*<sup>1</sup> and
[passes to the singular test](JabinWang/ShearBarrierVariation.lean).
Choosing *b* = *m*−*a* excludes every 1 < *a* < *m*.

[Concrete checks](Checks/ShearMultiplier.lean) include arbitrarily
small positive multiples of *r*<sup>−3/2</sup> in dimension three. In
dimension four a single compressible kernel exhibits all three regimes
at powers 1, 2 and 5/2.

#### Optimal weak integrability for arbitrary shear speeds

[**`Shear.weak_iff`**](JabinWang/ShearWeakThreshold.lean) fixes
*N* ≥ 1, positive time, positive diffusion, an admissible parallel
interaction, *q* ≥ 1 and *ε* > 0. For shears with bounded
distributional divergence zero, the following are equivalent.

* 2*q* ≥ *m*.
* Every transverse speed in weak *L*<sup>*q*</sup> gives a solution with the
  Theorem 1 estimates for every finite-entropy initial law.
* Every field with strong *L*<sup>*q*</sup> norm below *ε* gives a
  probability solution of (6) for every such initial law.

The [quadratic form bound lifts](JabinWang/ShearFormLift.lean) from
*m* to *m*+1 dimensions with the same constant. Testing it on the free
particle evolution establishes the [initial-law criterion](JabinWang/ShearFormSolution.lean)
for arbitrary speeds at the weak endpoint when *m* > 2. The low-dimensional
result above covers *m* ≤ 2.

For speeds comparable to *r*<sup>−*a*</sup>, the [exact quadratic threshold](JabinWang/ShearFormThreshold.lean)
is *a* < *m* and *a* ≤ 2. Necessity follows from the [weighted moments](JabinWang/ShearFormMoment.lean)
of a form-bounded speed. Thus for this class of integrable speeds,
[the quadratic bound is equivalent to universal solvability](JabinWang/ShearWeakEndpoint.lean).
The [endpoint example](Checks/ShearWeak.lean) uses *m* = 3 and
*r*<sup>−2</sup>, which belongs to weak *L*<sup>3/2</sup> and fails strong *L*<sup>3/2</sup>.
It gives the full terminal equation for the compressible interaction.

#### Comparing transverse occupation under bounded drift

The following extension of the shear analysis allows the transverse
law to change. Let *m* ≥ 2, let *ν* be a common initial probability
law, and write *μ*, *τ* for two transverse occupation measures with
densities. The [transport inequalities](JabinWang/GreenTransport.lean)
require a mass bound *T* and, for every smooth nonnegative periodic *u*,
```math
\int (-\sigma\Delta u-B|\nabla u|_1)\,d\mu
\le \int u\,d\nu
\le \int \big(\sigma|\Delta u|+B(|\nabla u|_1+u)\big)\,d\mu.
```
The second measure may have different parameters $T',\sigma',B'$.
Both viscosities must be positive.
[**`Shear.Green.comparison`**](JabinWang/GreenComparison.lean)
gives constants *A*, *D* > 0 depending only on *m* and the two parameter
triples such that $`\mu\le A\,dy+D\tau`$. Interchanging the measures
gives the reverse estimate with its own constants.

The proof uses [regularized periodic potentials](JabinWang/GreenPotential.lean)
of order $s=m/2-1$, including the logarithm at *m* = 2.
An auxiliary potential of order *s*−1/4 controls the
[lower order errors](JabinWang/GreenTransportTests.lean) in the
Laplacian and the drift. A [two-sided bound](JabinWang/GreenChargeComparison.lean)
then compares the integrals of translated kernels
$m\delta(\delta+Q)^{-m/2-1}$ against the two measures. Their
[normalized convolutions](JabinWang/GreenLimit.lean) recover periodic
test functions as *δ* ↓ 0. Finally, one sequence of
[smooth indicator approximations](JabinWang/GreenIndicators.lean)
works for both densities.

Thus every $g\in L^1(dy)$ is integrable against one occupation
exactly when it is integrable against the other. With *τ* fixed,
the [truncation tails](JabinWang/GreenIntegrability.lean) tend to zero
uniformly in *μ*. A [uniform initial marginal](JabinWang/GreenUniformStart.lean)
even gives $`\mu\le C\,dy`$. The [check in three transverse dimensions](Checks/GreenComparison.lean)
uses *r*<sup>−5/2</sup>, beyond the quadratic form threshold.

#### The weak equation with bounded transverse motion

[**`Shear.visit_transport`**](JabinWang/ShearTransverseTransport.lean)
derives both occupation inequalities from (6) and the probability
conditions alone. The transverse components of *F* are essentially
bounded by *A*. Each transverse component of *K* has a bounded periodic
density with bound *B*. The longitudinal components do not enter these
bounds. The [particle action](JabinWang/ShearTransverseRows.lean)
is evaluated off the diagonal, so the values of these densities at zero
are immaterial. For every 0 < *s* ≤ *T* the transport constant is
$A+B+1/s$. The [time argument](JabinWang/CutoffSourceBounds.lean)
uses compact tests, almost everywhere nonnegativity and the continuous
primitive of the generator. It requires no terminal trace.
The [one-dimensional estimate](JabinWang/GreenLineDensity.lean)
uses the Green exponent −1/2, yielding a
[comparison in all dimensions](JabinWang/GreenComparisonAll.lean).

For a finite-entropy initial density, [comparison with unit heat](JabinWang/ShearTransportHeat.lean)
identifies the integrable speeds for each label. Take
$F(x)=g(y)e_0+H(x)$. If the background *H* is bounded, the
[full particle current](JabinWang/ShearTransverseCurrent.lean)
and the [necessary heat criterion](JabinWang/ShearTransverseNecessity.lean)
follow already for probability solutions of (6).
For entropy solutions the longitudinal component of *H* may itself
be unbounded, provided $|H|$ satisfies the quadratic form bound and
the transverse components are bounded.
[**`Shear.theorem1_transverse`**](JabinWang/ShearTransverseTheorem1.lean)
recovers the terminal equation together with Theorem 1. Integrability of
*g* follows from the two distributional divergence assumptions on *F*
and *H*. The [four-dimensional obstruction](Checks/TransverseMotion.lean)
persists for a nonparallel compressible interaction and a transverse
external compression.

#### Existence with transverse motion

For $F(x)=g(y)e_0+H(x)$, the [input assumptions](JabinWang/ShearPerturbationData.lean)
require bounded distributional divergence of the **sum**, periodicity
and measurability of *g*, the form bound on $|H|$ and the transverse
bounds above. The proof recovers integrability of *g* and the divergence
of *H* from these assumptions. Suppose both negative Sobolev conditions
on *K* hold, and fix *N* > 0, a finite-entropy density *p*, a positive
diffusivity and a positive time horizon.
[**`Shear.transverse_criterion`**](JabinWang/ShearMixedExistence.lean)
proves that each of the following is equivalent to
`Shear.Admissible p g 1 1`.

* There is a solution with the closed traces and estimates of Theorem 1.
* There is an entropy solution in the compact formulation with initial
  law *p*.

For bounded *H* even [probability solutions of (6)](JabinWang/ShearMixedCriterion.lean)
give the same criterion. The condition holds automatically for *m* ≤ 2,
and for *m* > 2 it suffices that *g* lie in weak *L*<sup>*m*/2</sup>.

The construction [smooths the background](JabinWang/ShearTransverseCorrection.lean)
while preserving its divergence and a uniform transverse bound.
The [occupation measures](JabinWang/ShearVisitMajorants.lean) of the
approximating systems have a common majorant integrating the speed.
[Projection and truncation](JabinWang/DominatedProjections.lean)
give convergence of the shear term. [The two drift terms](JabinWang/ShearMixedChange.lean)
pass to the limit along the same family, and the
[compact equation](JabinWang/ShearMixedCompact.lean) retains both.

[Power shears](JabinWang/ShearMixedPower.lean) of order 2 < *a* < *m*
still require exactly the initial moment of order *a*−2 for each label.
The [four-dimensional tests](Checks/MixedShear.lean) combine a speed of
order 5/2, an inverse-square background with compression, a nonparallel
interaction and any admissible longitudinal distribution. Changing the
initial bias from 2 to 5/2 rules out even an entropy solution.
[The family theorem](JabinWang/ShearMixedFamily.lean) makes one choice of
solutions and gradients for all particle counts. With a reference
solution and the convergence assumptions in Corollary 1, it gives
uniform entropy convergence and, under initial exchangeability, the
fixed and growing marginal bounds.

#### Probability solutions and zero diffusivity

The [site bound](JabinWang/ShearSiteBound.lean) means that
$|g(y)|\le C+D|F(x)|$ almost everywhere. This allows
[unbounded backgrounds](JabinWang/ShearSiteLowerBounds.lean), for
example a longitudinal component of the same sign as *g*.
[**`Shear.site_probability_iff`**](JabinWang/ShearSiteCriterion.lean)
then gives the same existence criterion for probability solutions
as for entropy solutions.

For arbitrary real diffusivity, a bound of this kind on the transverse
power of order 2 < *a* ≤ *m* forces the initial moment of order *a*−2.
The [proof](JabinWang/ShearPowerTrace.lean) uses only a positive
prefix, probability data, the compact equation and the transverse
bounds. In particular, [`Shear.transverse_no_flow_iff`](JabinWang/ShearSiteCriterion.lean)
characterizes failure at **every** diffusivity and positive horizon
when the shear also has the matching upper bound and 2 < *a* < *m*.

At zero diffusivity the [barrier](JabinWang/ShearBarrierEnvelope.lean)
costs just one derivative. For *a* > 1 this gives the stronger necessary
moment of order *a*−1. In the [four-dimensional example](Checks/StableShear.lean)
the bias 2 works at every positive diffusivity and fails at zero.
The bias 5/2 fails at all diffusivities. The
[small counterexample](JabinWang/ShearStableFailure.lean) allows
arbitrarily small shear in *L*<sup>*q*</sup> for $0<q<m/2$ and initial laws
approaching the uniform product in total entropy and *L*<sup>1</sup>.
One choice works against every bounded measurable background and
every interaction satisfying the transverse bound.

#### An explicit criterion using only the initial data

For *m* ≥ 2, define
```math
d(x,y)=\sum_{j=1}^m(1-\cos(2\pi(x_j-y_j))),\qquad R=1+2m,\qquad s=m/2-1.
```
The [periodic kernel](JabinWang/GreenPairLimit.lean) is
```math
G_m(x,y)=
\begin{cases}
+\infty & d(x,y)=0,\\[2pt]
\log R-\log d(x,y) & d(x,y)>0,\ m=2,\\[2pt]
(d(x,y)^{-s}-R^{-s})/s & d(x,y)>0,\ m>2.
\end{cases}
```

Let *ν*<sub>*i*</sub> be the transverse marginal of label *i* under the
initial probability law. Under the assumptions of the
[existence theorem](#existence-with-transverse-motion),
[**`Shear.pair_criterion`**](JabinWang/ShearPairCost.lean)
replaces the heat test by the following condition for every label.
```math
\int\!\!\int |g(x)|\,G_m(x,y)\,dx\,d\nu_i(y)<\infty .
```
This has the same meaning for probability solutions when the
[site bound](#probability-solutions-and-zero-diffusivity) holds.
The [energy identity](JabinWang/GreenSingularIntegral.lean) uses
extended nonnegative integrals, including at coincident points.

The proof [bounds the mass of each regularized charge](JabinWang/GreenMassUpper.lean)
using stationary volume. The two [normalized comparison estimates](JabinWang/GreenTwoSided.lean)
pass to the limit on nonnegative tests. This gives a
[comparison in both directions](JabinWang/GreenRepresentation.lean)
between the occupation measure and the potential of the starting law
times volume, up to constants and an additive multiple of volume.
[Symmetry](JabinWang/GreenEnergyIntegral.lean) transfers the potential
to the speed. Its [real representative](JabinWang/GreenSpeedPotential.lean)
is integrable against volume. [Tests](Checks/GreenCost.lean) verify
automatic finiteness in the plane, divergence at the critical bias in
three transverse dimensions, and invariance under a change of the
longitudinal dependence that preserves the transverse marginals.

#### Which speeds work for every finite-entropy initial law?

For the perturbed shears above, write
$`W_g(y)=\int |g(x)|G_m(x,y)\,dx`$ when *m* ≥ 2.
[**`Shear.transverse_universal_iff`**](JabinWang/ShearUniversalSolvability.lean)
gives the following characterization at **any one** fixed positive
particle count, diffusivity and horizon. Every finite-entropy initial
density admits a solution with the estimates of Theorem 1 if and only if
```math
\int \exp(t W_g(y))\,dy < \infty \quad\text{for some }t>0.
```
The same equivalence holds for entropy solutions. Under the site bound,
it also holds for weak probability solutions. This classification is
an extension of the paper's conditional entropy estimate.

[The exponential moment](JabinWang/ShearAutomaticCost.lean) is automatic
for *m* ≤ 2 and follows from a quadratic form bound on *g* in every
dimension. In particular the criterion applies at critical weak
*L*<sup>*m*/2</sup> for *m* > 2. For a speed comparable to an integrable power
of order *a*, the [exact threshold](JabinWang/ShearUniversalCost.lean)
is *a* ≤ 2.

The [entropy duality argument](JabinWang/EntropyExponentialDual.lean)
works on any probability space. If no positive exponential moment exists,
[truncated exponential tests](JabinWang/EntropyTailBlock.lean) contribute
one unit of expectation each. Their masses and entropy costs admit
[summable bounds](JabinWang/EntropySeriesCost.lean). After adding a
constant and normalizing, the [density](JabinWang/EntropyExceptionalLaw.lean)
has arbitrarily small entropy, a lower bound arbitrarily close to one,
and infinite expectation. [Randomizing one label](JabinWang/ShearNearUniform.lean)
gives exchangeable joint densities with the same failure at every label.

The [exceptional family](JabinWang/ShearUniversalFailure.lean) can be fixed
before choosing a horizon, a positive viscosity or an interaction.
It converges to the uniform product in total entropy and *L*<sup>1</sup>.
Consequently even [existence on an unbounded subsequence](JabinWang/ShearUniversalFamily.lean)
for each such family forces the exponential moment.
[Regression tests](Checks/ExponentialCost.lean) cover the critical and
supercritical powers with compression.

#### Solvability beyond the quadratic form condition

[**`Shear.nonform_speed_iff`**](JabinWang/ShearUniversalNonform.lean)
gives a sharp distinction. Exactly for *m* ≥ 2, there are nonnegative
periodic speeds of arbitrarily small *L*<sup>1</sup> norm with the exponential
moment above and **no** finite constant *C* in
```math
\int |g|u^2\le C\int (u^2+|\nabla u|^2).
```
The [planar test functions](JabinWang/ShearPlanarPeak.lean) have height
*L* and energy at most a fixed multiple of *L*. Concentrating smooth
positive mass near their maxima and [summing over scales](JabinWang/ShearPlanarNonform.lean)
violates every candidate bound. The exponential moment still follows
from planar integrability.

[Coordinate projection](JabinWang/ShearCoordinateCost.lean) preserves
the exponential criterion in both directions. It also preserves
[each form constant](JabinWang/ShearCoordinateLift.lean). Thus the same
profile works on any two transverse coordinates. Even a speed dominated
by a [finite sum](JabinWang/ShearUniversalDomination.lean) of integrable
planar speeds has the exponential moment, with overlaps allowed.

[**`Shear.transverse_nonform`**](JabinWang/ShearNonformSolvability.lean)
keeps the prescribed divergence of any allowed background and gives a
single perturbed field outside the form class for which all finite-entropy
data admit solutions. The [compressible example](Checks/UniversalNonform.lean)
includes a critical inverse-square background and transverse interaction.

#### Common particle families for the shear criterion

[**`Shear.family_iff`**](JabinWang/ShearFamily.lean) constructs
all the particle laws and gradients before choosing a reference
density. They work for every comparison in Theorem 1, including the
first-order variant. [Corollary 1](JabinWang/ShearChaos.lean) gives
the uniform entropy and fixed marginal limits for converging viscosities
and vanishing normalized initial relative entropy.

For the uniform reference one can match the comparison diffusivity
to each particle system. If $\inf_N\sigma_N>0$ and the initial
**total** relative entropy is bounded independently of *N*,
[**`Family.rate`**](JabinWang/ShearFamilyRate.lean) gives a common
constant *D* such that, uniformly in $s\in[0,T]$,
```math
H_N(s)\le D/N,\qquad
\|\rho_{N,k}(s)-1\|_1\le\sqrt{2kD/N}.
```
The second bound uses exchangeability. There is no viscosity
convergence requirement. [The modulated power family](JabinWang/ShearTiltedChaos.lean)
therefore has propagation of chaos for every $k_N=o(N)$ in its
entire existence range. A [test](Checks/ShearChaos.lean) with *σ*<sub>*N*</sub> = *N*
takes $k_N=\lfloor\sqrt N\rfloor$ and the compressible kernel above.

#### Full particle convergence and the solvability threshold

Write *D*<sub>*N*</sub> for the **unnormalized** relative entropy with respect
to the uniform product measure. For a probability density *u* of
finite entropy, the mixture $p_N(X)=N^{-1}\sum_i u(x_i)$ satisfies
```math
D_N(p_N)\le
\int u\log(1+u/N)\,d\mu-\int\frac{u}{N+u}\,d\mu.
```
The [one-coordinate tangent estimate](JabinWang/RandomLabelTangent.lean)
retains the correction from the other labels. The first integrand
is bounded by $u\log u+1$ and tends to zero. Thus
[the total entropy tends to zero](JabinWang/RandomLabelTotal.lean)
even if *u* has no second moment.

For divergence-free external fields and interactions, [inequality (8)](JabinWang/JointEntropy.lean)
gives $D_N(\rho_N(s))+\sigma_N I_N([0,s])\le D_N(p_N)$,
where *I*<sub>*N*</sub> is the total integrated Fisher information.
[**`joint_incompressible`**](JabinWang/JointEntropyLimit.lean)
propagates vanishing total entropy and controls the entire joint
*L*<sup>1</sup> error uniformly in time. [Projection](JabinWang/JointDistance.lean)
controls all ordered marginals simultaneously, including order *N*.
The estimate allows *N*-dependent drifts and kernels and requires
neither exchangeability nor a common positive lower bound on viscosity.

[**`Shear.tilted_joint`**](JabinWang/ShearJointEntropy.lean) applies
this conclusion throughout $a+b<m+2$ for incompressible parallel
interactions and arbitrary positive viscosities. On the critical line,
[**`Shear.small_joint_counterexample`**](JabinWang/ShearJointFailure.lean)
gives a single divergence-free field of arbitrarily small *L*<sup>*q*</sup> size
for $0<q<m/2$, *m* > 2. The symmetric initial laws converge in both
total entropy and joint *L*<sup>1</sup>, yet (6) has no probability solution
for any *N* ≥ 1 and any parallel interaction.
[A four-dimensional check](Checks/ShearJoint.lean) uses
$\sigma_N=1/(N+1)$ and *a* = 5/2 on both sides of the threshold.

### Definition 2 and exceptional times

[`SingularEntropySolution`](JabinWang/SingularEntropySolution.lean) uses (8)
with the weak particle gradient *w*<sub>*i*</sub> and its unweighted Fisher integral.
The [score construction](JabinWang/FisherScore.lean) sets $u_i=w_i/\rho_N$
on the positive set and zero elsewhere. The weak gradient vanishes on
vacuum under the finite Fisher convention. The weighted score energy is
exactly the Fisher integral, and [coordinate testing](JabinWang/CoordinateTrace.lean)
gives the weak trace identity for the diffusion.

After centering, both families of tests use the same drift. The empirical
divergence acts on the density by pairing *U* with its negative gradient.
For the mean divergence, [shifted mollifiers](JabinWang/ShiftedApproximation.lean)
and [score duality](JabinWang/MeanDuality.lean) identify the convolution
with the [corresponding gradient pairing](JabinWang/MeanDivergence.lean).
The [particle actions](JabinWang/KernelPairings.lean) follow from these
identities, the field bounds and the finite Fisher information.

[`EntropySolutionOnTests`](JabinWang/Definition2.lean) records mass,
nonnegativity, finite entropy and score energy, a weak gradient identity,
the particle equation on a specified class of smooth tests, and (8).
It uses the distributional action of the singular drift. The regularity
and kernel inputs are separate from the entropy solution.

For each fixed smooth test *φ*, write $p(s)=\int\rho_N(s)\varphi(s)$.
Let *w* be the integrable source comprising the time derivative of the
test, drift and diffusion. [The weak time equation](JabinWang/WeakTimeBalance.lean)
for smooth *η* with $\eta(T)=0$ reads

```math
\int_0^T (p(s)-p(0))\eta'(s)\,ds=-\int_0^T w(s)\eta(s)\,ds.
```

Taking $`\eta(q)=\int_q^T g(s)\,ds`$ and [exchanging the time integrals](JabinWang/TimePrimitive.lean)
gives $`p(s)-p(0)=\int_0^s w(q)\,dq`$ almost everywhere. The exceptional
set may depend on *φ*. The proof intersects full-measure sets
only for the countable sequence of mollified logarithms.

[Time integrability of the entropy](JabinWang/EntropyTimeIntegrable.lean)
follows from (8), the empirical divergence pairing, Young's inequality
and the bound on $\log r$. [The entropy comparison](JabinWang/Theorem1AE.lean)
uses Fisher information and the interaction integral up to each good time.
[Almost-everywhere Grönwall](JabinWang/AlmostEverywhereTime.lean) bounds a
continuous majorant. For *T* > 0, first pass to all times for each smooth
joint test. The [distributional trace](JabinWang/DistributionalTrace.lean)
is the unique continuous representative of its scalar pairing on the
closed interval, whenever the weak time balance holds for that test.

For densities *p* and *q* of mass one, with *q* > 0, consider

```math
D_\varphi(p,q)=\int p\varphi+1-\int q e^\varphi.
```

A [uniform bound on this functional](JabinWang/EntropyDual.lean) over
bounded measurable tests implies both integrability of $p\log(p/q)$
and the same bound on its integral. The proof truncates the log ratio
and uses Fatou's lemma, treating *p* = 0 separately. On the joint torus,
[periodizing and smoothing](JabinWang/PeriodicEntropyTests.lean) gives
bounded smooth tests converging almost everywhere. The common bound
allows [passage to the limit](JabinWang/EntropyTestContinuity.lean)
under both densities.

For a weakly continuous joint law, [this dual argument](JabinWang/EntropyTraces.lean)
proves the all-time estimate without assuming finite relative entropy
at exceptional times. It then proves lower semicontinuity. A representative
for each scalar pairing alone does not identify a common density. Also,
the one-particle marginals alone do not determine the joint entropy.

[Exceptional-time tests](Checks/ExceptionalTime.lean)
show why a single modified endpoint can violate the pointwise estimate.
[A unit source](Checks/WeakTimeBalance.lean) checks the sign of the time
derivative and the initial value term. [Entropy tests](Checks/EntropyLimits.lean)
cover a density vanishing on one atom, a discontinuous joint test and
the terminal bound for the uniform law.

### Selecting the joint law at every time

[Equation (6) on joint tests](JabinWang/JointLiouville.lean) uses test
functions $\eta(t)\varphi(X)$ with $\eta(T)=0$. Here *φ* is any
smooth bounded periodic function of the full configuration. This
provides information about correlations that is unavailable from tests
of the form $\sum_i f(t,x_i)$. The diffusion term is computed from the
joint Laplacian of *φ*. The drift is supplied as an integrable
distributional action on the test gradient.

1. For each test, the time balance selects a unique continuous scalar
   pairing. The exceptional set may depend on the test. At a fixed
   time *s*, [the trace filter](JabinWang/EssentialTrace.lean) takes
   limits through neighborhoods of *s* modulo null sets in [0, *T*].
2. The [uniform entropy bound](JabinWang/RepresentativeBound.lean)
   from (8) gives [uniform absolute continuity](JabinWang/EntropyUniform.lean)
   at good times. Approximation by smooth periodic tests therefore
   extends the limits to every bounded measurable observable.
3. The indicator limits are finitely additive. Uniform control on sets
   of small volume gives countable additivity and absolute continuity.
   The [Radon–Nikodym construction](JabinWang/SetwiseDensity.lean) and
   [finite grid approximation](JabinWang/SetwiseTests.lean) recover one
   probability density realizing all the pairings at *s*.
4. Setwise continuity gives a measurable probability kernel. Its
   [jointly measurable derivative](JabinWang/JointMeasurable.lean)
   preserves the law at each time. A [countable family of tests](JabinWang/TorusSeparation.lean)
   identifies the original and selected laws outside a single null set
   of times and identifies the prescribed initial law.
5. [`JointLimit.continuous`](JabinWang/JointLimit.lean) gives continuity
   of pairings with every bounded measurable test. This is weak continuity
   in *L*<sup>1</sup>. [Uniqueness](JabinWang/JointUniqueness.lean) is equality
   almost everywhere in space at each fixed time.

A [terminal-time example](Checks/JointRepresentative.lean) changes the
last value of a stationary uniform flow to an arbitrary density of mass
one. For zero drift and zero diffusion the distributional equation is
unchanged. The construction recovers the uniform terminal law. This
example tests the trace argument separately from the positive-diffusion
estimate in Theorem 1.

### Initial smoothness and Remarks 1 and 2

The hypotheses on the reference solution in Theorem 1 are genuine
assumptions. Consider a shear *F* = *fe*<sub>*i*</sub> whose integrable, signed
speed is independent of coordinate *i*. Its [distributional
divergence vanishes](JabinWang/ShearDirection.lean). Start with
$r_0(x)=1+a\cos(2\pi x_i)$ for 0 < *a* < 1. This smooth positive density
has unit mass and [a common bound at every Sobolev exponent](JabinWang/ShearRegularity.lean).

* A reference with the regularity of Theorem 1 forces *f* ∈ *L*<sup>*p*</sup> for
  [every finite exponent](JabinWang/ShearSpeedEstimate.lean). Even the
  single embedding exponent *d*+1 forces $f\in L^{d+1}$.
* Finiteness of the displayed Hessian growth rate forces an
  [exponential moment](JabinWang/ShearCurvatureTest.lean) of $|f|$.
* At zero viscosity, a single bounded spatial derivative already
  [forces](JabinWang/ShearInviscidBound.lean) *f* ∈ *L*<sup>∞</sup>.

These implications allow both negative Sobolev norms of the interaction
in Theorem 1. On a [common short interval](JabinWang/ShearTraceInterval.lean)
the density stays within *a*/4 of its initial value. Testing against
$\sin(2\pi x_i)z(x)$ for smooth transverse *z* then yields a lower
bound involving $2\int fz-\int |fz|$. The [mean transport](JabinWang/ShearTransportCost.lean)
and [viscous action](JabinWang/ShearDiffusionTest.lean) are bounded in
the dual norm. A [signed truncation](JabinWang/ShearDualCutoff.lean)
recovers the speed norm without assuming that moment exists.

The [two-dimensional example](Checks/Remark1.lean) takes the inverse
square root of the fractional part of the second coordinate. The
constant density solves the same equation for every viscosity.
The cosine data cannot propagate the required regularity for any
positive time. This illustrates the qualification about the external
field in Remark 2.

For zero interaction and positive viscosity, the [same example has a
weak entropy solution](Checks/Remark1Weak.lean). Every such solution
fails the second-order hypothesis on every positive initial subinterval.
[Scalar existence](JabinWang/SingleParticleExistence.lean) follows from
Proposition 1 for a field satisfying the multiplier condition. With
one label the interaction sum vanishes. The [change of variables](JabinWang/SingleParticleCell.lean)
preserves the [terminal weak equation](JabinWang/SingleParticleTrace.lean),
the [weak gradient](JabinWang/SingleParticleGradient.lean) and the
[full entropy dissipation](JabinWang/SingleParticleDissipation.lean),
including the convention on the vacuum set.

### Derivative bounds at every time

[**`reference_sobolev_closed`**](JabinWang/ReferenceSobolevClosed.lean)
starts from (2) with compact time tests and does not require a particle
solution. It gives a continuous version *v* solving the equation for
arbitrary smooth periodic tests vanishing at the terminal time. The
[canonical derivatives](JabinWang/CanonicalSobolevSlice.lean) of this
single version realize every prescribed *W*<sup>2, *p*</sup> bound simultaneously
on **all** of [0, *T*]. This includes *p* = 1 and, when separately assumed,
*p* = ∞. Every original constant is retained. The bound at time zero
also applies to the [input initial law](JabinWang/ReferenceSobolevTimes.lean).

For a fixed exponent and a fixed target time, take a sequence of good
slices for that exponent and for *p* = 2. The second bound supplies
[weak compactness](JabinWang/CellMomentCluster.lean). The first bound
defines a [closed convex subset](JabinWang/WeakMomentBall.lean) of *L*<sup>2</sup>,
so it survives passage to the limit. Passing both
[weak derivative identities](JabinWang/ClosedSobolevSlice.lean) to the
limit identifies the witnesses with the canonical spatial derivatives.
This argument does not intersect uncountably many full-measure sets.

[**`theorem1_sobolev_closed`**](JabinWang/Theorem1SobolevTimes.lean)
uses this version for the entropy estimate at every time. The
[terminal-slice example](Checks/ReferenceSobolevTimes.lean) explains why
the distinction between the input and the selected version matters. A
density equal to one before *T* and zero at *T* passes the compact weak
tests. Its continuous reference has terminal value one everywhere.

### Classical spatial gradients and the coefficient in Theorem 1

[**`reference_classical`**](JabinWang/ReferenceClassical.lean) gives a
version whose spatial derivative is jointly continuous in time and
position, including both endpoints. The weak derivative formula first
gives [continuity of the smoothed gradients](JabinWang/GradientIntegral.lean).
At exponent *d*+1 the [Morrey estimate](JabinWang/GradientMorrey.lean)
controls the error uniformly over the whole time interval. Convergence
of the [Fréchet derivatives](JabinWang/GradientUniform.lean) identifies
each canonical gradient with the [classical one](JabinWang/GradientClassical.lean)
at every point.

[**`theorem1_classical`**](JabinWang/Theorem1Classical.lean) writes the
coefficient using the Euclidean length of this gradient at a **single
point** of $[0,T]\times[0,1]^d$. The [maximum](JabinWang/GradientAttained.lean)
is exactly the iterated essential supremum of the gradient of the
original input. It works for all diffusion floors and evaluation times.
In the [stationary vortex example](Checks/Gradient.lean), no time
slice of the selected reference is twice continuously differentiable.

### The continuous reference from Sobolev data

The paper assumes $r\in L^\infty([0,T],W^{2,p}(\mathbb T^d))$ for every
finite *p*. [`TorusReferenceData`](JabinWang/TorusReferenceData.lean)
uses *p* = *d*+1 for the representative construction. It requires a jointly
measurable density, a periodic initial trace of unit mass, and *r* ≥ *c*
almost everywhere on the cell. On almost every time slice the periodic
density and its first and second weak spatial partials have cell *L*<sup>*d*+1</sup>
norms at most *B*. The derivative witnesses may be chosen independently
on each slice.

[`TorusSobolev`](JabinWang/TorusSobolev.lean) tests all these derivatives
against smooth periodic functions. [Periodizing compactly supported
tests](JabinWang/PeriodizedTest.lean) commutes with differentiation and
preserves pairings with periodic coefficients. In the other direction,
[mollification](JabinWang/PeriodicParts.lean) transfers weak derivatives
on the cover to the cell. Differentiating spatial mollifications twice
in succession gives [jointly measurable versions](JabinWang/CanonicalDerivatives.lean)
from *r* alone. On every good slice they agree almost everywhere with the
supplied derivatives. In particular [`densityHessianSize`](JabinWang/TorusReferenceData.lean)
is independent of those choices.

The [all-exponent example](Examples/SobolevFlux.lean) starts with
the density and total velocity. For each real *p* ≥ 1 it assumes the
existence of spatial derivatives at almost every time with a bound
*B*(*p*). The exceptional times and derivative versions may depend on
*p*. Taking $B=B(d+1)$ gives the representative and derivative bounds
below. To check the example, run `lake env lean Examples/SobolevFlux.lean`.

#### Spatial estimate

Let *S*<sub>*n*</sub> denote smoothing at radius $2^{-(d+1)n}$. For a periodic
component *f* with cell norm at most *B*, the
[bound for normalized bumps](JabinWang/SobolevAverage.lean) is
$`\|S_n f\|_\infty\le 3B\,2^{dn}`$. It follows by Jensen's inequality
and a covering by neighboring cells. For $f=\partial_j r$ the same
bound applies to the mollifications of all its weak derivatives.
[Comparing successive scales](JabinWang/DyadicGradient.lean) through the
common double convolution gives

```math
\|S_{n+1}f-S_nf\|_\infty \le 3Bd(2^d+1)2^{-n}.
```

Summing the series and identifying the almost-everywhere limit gives the
[explicit spatial bounds](JabinWang/SobolevEmbedding.lean)

```math
G=3B\bigl(1+2d(2^d+1)\bigr),\qquad
|\partial_j r|\le G\quad\text{a.e.},\qquad
|v(t,x)-v(t,y)|\le dG\|x-y\|_\infty .
```

[Spatial differentiation of the bump](JabinWang/MeasurablePartials.lean)
makes each approximate derivative jointly measurable. A pointwise limsup
recovers the specified weak derivative almost everywhere on each good
slice. [`SobolevSlab.fields`](JabinWang/SobolevFields.lean) repeats this
construction for the Hessian, clips the gradient at its proven essential
bound and chooses zero Hessian entries on discarded time slices. Each
selected Hessian entry has cell *L*<sup>1</sup> norm at most *B* at every time.
The spatial derivative identities are asserted at almost every time.

#### Equation (2) on the torus

For $`V=F+K*r`$, [`SpaceTimeFluxEquation`](JabinWang/SpaceTimeFlux.lean)
uses smooth spatially periodic *φ* with $\varphi(T,\cdot)=0$.
Writing $Q=[0,T]\times\mathbb T^d$, the identity is

```math
\int_Q r\,\partial_t\varphi
+\int_{\mathbb T^d} r(0,x)\varphi(0,x)\,dx
=-\int_Q \big(r V\cdot\nabla\varphi+\sigma r\,\Delta\varphi\big).
```

The [product-test formulation](JabinWang/TorusFlux.lean) first takes
$\varphi(s,x)=\eta(s)\psi(x)$. Choosing *ψ* = 1 gives
[conservation of mass](JabinWang/FluxMass.lean) at almost every time.
The proof checks [integrability of the flux action](JabinWang/FluxIntegrability.lean)
in time, including for an external field with no uniform velocity bound.

For each good slice, the following steps identify the source.

1. [Move the gradient in the convolution](JabinWang/ConvolutionTest.lean)
   onto the translated spatial test. The matrix potential then pairs
   with a Hessian and vanishes by its zero double divergence. This gives
   [the weak identity](JabinWang/MeanWeakDivergence.lean)
   $`\mathrm{div}(K*r)=(\mathrm{div}\,K)*r`$.
2. [Apply the product rule](JabinWang/TransportProduct.lean) to
   *rV* by mollifying the density. The uniform bounds on the mollified
   density and its gradient permit passage to the limit against *L*<sup>1</sup>
   velocity components. [Two integrations by parts](JabinWang/FluxParts.lean)
   identify the diffusion term.
3. [Transfer the time equation](JabinWang/TorusTimeEquation.lean) between
   the cell and the cover. A smooth bump divided by its positive lattice
   sum lifts any periodic test to one of compact support. This gives
   [equivalence with the expanded source](JabinWang/TorusFlux.lean) in
   both directions.

[`TorusFluxEquation.representative`](JabinWang/FluxPaths.lean) constructs
a continuous density and an integrable time derivative using only the
one-particle data. Along almost every spatial path, [integration by parts
in time](JabinWang/TimePathTest.lean) then recovers arbitrary space-time
tests. Thus [both test formulations agree](JabinWang/FluxEquivalence.lean).
Checks cover [a singular shear](Checks/Flux.lean) outside *L*<sup>2</sup> and
[stationary balance between transport and diffusion](Checks/FluxBalance.lean).

The [shear example](Examples/FluxShear.lean) proves the Hessian size
is zero and identifies the uniform reference at every time. It has two
applications of `theorem1`.

- `theorem1_shear_joint` allows a kernel with nonzero divergence and
  takes any space-time particle entropy solution for that kernel.
- `theorem1_shear_uniform` constructs the solution for zero interaction
  and equal diffusion coefficients. The [spatial cancellation](Checks/Uniform/Partial.lean),
  [weak drift](Checks/Uniform/Drift.lean) and [time integration](Checks/Uniform/Time.lean)
  give the [uniform entropy solution](Checks/Uniform/Law.lean). The bound
  in Theorem 1 simplifies to 1/*N* on the entire closed interval. The
  uniform law itself has zero relative entropy.

The centered entry point is also checked. After `lake test`, run
`lake env lean Examples/FluxShear.lean`.

#### Recovering time traces from equation (2)

[`SobolevSlab.ofFlux`](JabinWang/ReferenceFlux.lean) uses the divergence
form of (2) with locally integrable flux $`J=r(F+K*r)`$. For every smooth
compactly supported spatial test *ψ*, the source for the pairing is

```math
\int J\cdot\nabla\psi\,dx+\sigma\int r\,\Delta\psi\,dx .
```

The flux hypothesis controls the first term. [Local integrability of
the periodic density](JabinWang/SobolevIntegrability.lean) controls the second. The flux
condition also follows from a locally integrable total velocity and
the essential density bound. This construction works without a function
representing $\partial_t r$ and without bounding the divergence of *J*.

For every bump center and radius, [the time balance](JabinWang/SobolevTime.lean)
gives a continuous scalar trace. The spatial Lipschitz estimate controls
differences of traces at two radii on good slices. Continuity extends
this comparison to both endpoints, and the uniform limit is jointly
continuous. A countable dense family of centers identifies the original
density outside one null set of times. [Periodicity, positivity and
mass](JabinWang/SobolevDensity.lean) then hold throughout [0, *T*].

When a locally integrable time derivative is available,
[`SobolevSlab.representative`](JabinWang/SobolevReference.lean) also
recovers the weak time equation with that derivative and the spatial
data required by the extension argument. The continuous density is
unique pointwise on the closed slab. A [terminal-time test](Checks/SobolevReference.lean)
changes a stationary unit density to zero at *T* and assigns arbitrary
derivative fields there. The selected density at *T* is one everywhere.

#### Bounds for the entropy argument

The [first-order representatives](JabinWang/PowerFields.lean) use
a countable sequence approaching the infimum of the admissible bounds.
Clipping the gradient at that infimum preserves its weak derivative.
The same proof transfers the selected Hessian's finite power and
the matrix column cancellation. The main estimate uses these bounds.

The paper's constant involves the ratio of the Hessian norm to *p*.
[`HessianSlope`](JabinWang/SobolevBounds.lean) allows a different null
set of times for each real *p* ≥ 1. If each entry has norm at most *pA*<sub>0</sub>,
intersecting the good sets for integer exponents and [summing over the
entries](JabinWang/HessianGrowth.lean) gives the envelope slope
$A=d^2 A_0$. The column cancellation against the matrix potential also
needs to hold only at almost every time. Both bounds and the cancellation
hold for the selected fields at every time, including discarded slices.

The [reference equation](JabinWang/ReferenceSource.lean) tests
$`\partial_t r=\sigma\Delta r-(F+K*r)\cdot\nabla r- r(f+(\mathrm{div}\,K)*r)`$ against products of space and time tests.
The two convolution identities supply a measurable version of the source.
The [material equation](JabinWang/MaterialEquation.lean) absorbs
$V\cdot\nabla r$ into the time derivative. The remaining source is bounded
by a constant plus *σ* times the sum of absolute Hessian entries.
The spatial bound on *V* then gives local integrability of the ordinary
time derivative. [Changing representatives](JabinWang/ReferenceCongruence.lean)
preserves the weak particle tests, matrix fluctuations and divergence
pairings. The initial product entropy is unchanged too.

### Extending the reference solution in time

[`ReferenceSlab`](JabinWang/ReferenceSlab.lean) records a continuous
representative on [0, *T*] and periodic lifts of its spatial derivatives.
The weak spatial identities hold for almost every time. The
[distributional time equation](JabinWang/ReferenceTimeEquation.lean)
tests $\partial_t r=g$ against a compactly supported spatial test and a
smooth temporal test vanishing at *T*. Fubini, continuity, and a countable
dense family of times give [one set of full spatial measure](JabinWang/TimeSections.lean)
on which
```math
r(s,x)=r(0,x)+\int_0^s g(u,x)\,du \qquad (0\le s\le T).
```

Choose a good interior slice $a\in(0,T)$. For *s* < 0 use
$\tau(s)=\min(-s,a)$, for 0 ≤ *s* ≤ *T* use $\tau(s)=s$, and for *s* > *T*
use $\tau(s)=\max(2T-s,a)$. The extension is $r(\tau(s),x)$. Its
[time derivative](JabinWang/ReflectedTime.lean) changes sign on the
two reflected pieces and vanishes on the constant tails. The boundary
terms at the four joins cancel. [Integration over slices](JabinWang/SliceDerivatives.lean)
recovers the space-time weak partial derivatives. In particular no
second derivative trace at either endpoint is required by this step.

- [`ReferenceSlab.extendPower`](JabinWang/PowerReflection.lean) reflects
  the time derivative, the material derivative and the finite-power
  envelope. The reflected envelope squared belongs to *L*<sup>*d*+1</sup> on
  each good spatial slice with the original uniform norm bound.
- [`ReferenceSlab.extendMaterial`](JabinWang/MaterialRegularity.lean)
  reflects the ordinary time derivative and the material derivative
  with the same sign. Their difference still has a spatial bound, and
  the reflected material derivative has local exponential moments.
- [`ReferenceSlab.extendWeak`](JabinWang/WeakReferenceExtension.lean)
  uses a bounded spatial gradient, a uniform spatial *L*<sup>1</sup> bound on each
  Hessian entry at almost every time, and a [locally integrable time derivative](JabinWang/ReflectedIntegrability.lean)
  on the slab. This extension does not use a transport bound.
- [`ReferenceSlab.extend`](JabinWang/ReferenceExtension.lean) obtains
  exponential moments for the weighted log tests using the Hessian
  growth bound and an affine estimate of the time derivative.
  [Equation (2)](JabinWang/SlabEquation.lean) supplies the latter under
  the stated bound on the transport term.
- [Restriction of the log tests](JabinWang/RestrictedLogTests.lean)
  returns the weak estimates to the original interval. Only the
  mollification takes place across the endpoints. The extended fields
  need not solve the PDE at other times.

The [unit density example](Examples/ReferenceExtension.lean) starts
with a function that vanishes outside [0, *T*]. The construction gives a
strictly positive extension agreeing on the entire original interval,
and the logarithmic test hypotheses follow. To check it separately, run
`lake env lean Examples/ReferenceExtension.lean`.

### Constructing smooth torus tests

The proof uses periodic lifts on $\mathbb R^d$ and Lebesgue measure on
the [fundamental cell](JabinWang/TorusMeasure.lean) $[0,1)^d$. The test
class consists of sums of a [smooth periodic function](JabinWang/TorusTests.lean)
evaluated at the particle coordinates. The time derivative, gradient and
diagonal Hessian blocks are computed from the scalar function.

- [Weak differentiation](JabinWang/WeakMollification.lean) commutes with
  convolution by a smooth normalized bump. The proof uses the reflected
  translated bump as a compactly supported test.
- [Space-time smoothing](JabinWang/PeriodicSmoothing.lean) preserves every
  spatial lattice period. The outer radius is $1/(n+1)$ and the inner
  radius is half as large. The same sequence works for every endpoint.
- The time-position marginal of each particle is absolutely continuous
  with respect to ambient Lebesgue measure. Lebesgue differentiation and
  [dominated convergence](JabinWang/DominatedTests.lean) yield the weighted
  norms in [`TorusLogRegularity.closure`](JabinWang/TorusLogTest.lean).
  Values on the two time slices use continuity of the lifted logarithm.
  A common integrable envelope under each full-interval marginal also works
  on shorter intervals. Bounded derivatives give constant envelopes.
- [Torus checks](Checks/TorusApproximation.lean) cover the unit reference
  density for arbitrary normalized particle flows and a moving cosine
  mode with a general finite trace measure.

The abstract [weak testing theorem](JabinWang/Theorem1Weak.lean) remains
available for other test classes when the weak data hold at every endpoint.
Its proof uses the [field estimates](JabinWang/Theorem1Fields.lean) and
[relative entropy balance](JabinWang/Theorem1.lean).

### Testing with the material derivative

For a smooth test *ψ* the [weak identity](JabinWang/MaterialTests.lean)
groups $\partial_t\psi+V\cdot\nabla\psi$ into a single term. For
$\psi=\log r$, equation (2) gives
```math
(\partial_t+V\cdot\nabla)\log r
=\sigma\frac{\Delta r}{r}-f-(\mathrm{div}\,K)*r.
```
The right side is bounded by a constant plus a multiple of the
Hessian envelope. The ordinary derivative
$\partial_t\log r$ differs from it by a function dominated by a spatial
multiple of $|F|+C$. This distinction matters for weighted smoothing.

1. Take the [forward time average](JabinWang/TimeAverage.lean) over $[q,q+h]$.
   The derivative of the average is a difference quotient bounded by
   $`2\|\log r\|_\infty/h`$ for fixed *h* > 0. Time translation preserves
   the spatial bound on the remainder. The main proof uses the
   [square bound](JabinWang/ShiftSquare.lean) to obtain weighted
   convergence in *L*<sup>1</sup>. The alternative proof uses Jensen's inequality
   and [exponential moments](JabinWang/TimeAverageMoment.lean).
2. Smooth the average in space and time. For fixed *h* the derivative
   bound gives the [time limit](JabinWang/AveragedLimits.lean).
   [Dominated convergence](JabinWang/AveragedGradient.lean) gives the
   gradient limit in *L*<sup>2</sup> and the drift pairing limit in *L*<sup>1</sup> using
   only the integrable drift and uniformly bounded gradients.
3. The two indices describe one countable family of smooth tests.
   At each good endpoint a [diagonal selection](JabinWang/IteratedClosure.lean)
   simultaneously handles both traces, all particles and all derivative
   components. [Closure of the logarithmic test](JabinWang/MaterialClosure.lean)
   and the [entropy argument](JabinWang/MaterialEstimate.lean) then give
   the estimate on the closed interval.

### Direct smoothing under stronger time regularity

The [reference hypotheses](JabinWang/ReferenceMoments.lean) concern *r*
on a periodic cover of space-time. They require a bounded continuous
density bounded away from zero, a bounded spatial gradient, and weak
derivatives with local exponential moments for $\partial_t r$ and each
Hessian entry. The gradient and the derivatives have measurable representatives.

1. [Linear growth](JabinWang/PeriodicLpGrowth.lean) of the spatial *L*<sup>*p*</sup> norms
   for integer *p* yields an exponential moment by the factorial bound.
   Periodicity extends integrability from the fundamental cell to compact
   subsets of the cover. For $H=\sum_{i,j}|\partial_{ij}r|$,
   [`TorusReferenceMoments.of_growth`](JabinWang/ReferenceGrowth.lean)
   uses this growth for *H* and an almost-everywhere estimate
   $|\partial_t r|\le C H + B$. The latter follows from the trace identity
   and bounded $\partial_t r-\sigma\Delta r$.
2. The [weak logarithm and quotient rules](JabinWang/WeakLogChain.lean)
   identify the derivatives of $\log r$. Boundedness of 1/*r* and of
   the gradient transfers the exponential moments to the log derivatives.
3. The [space-time entropy estimate](JabinWang/SpaceTimeEntropy.lean)
   follows from (8) before using the logarithmic test. It bounds the
   negative part of $\rho_N\log\rho_N$ as well as its integral.
4. [Convolution](JabinWang/SmoothedMoments.lean) gives uniform exponential
   moments of the smoothed fields on the observation cylinder. The
   [weighted limit](JabinWang/EntropyWeightedLimit.lean) uses entropy
   and a cutoff to control the tails. [Projection to each particle](JabinWang/WeightedSmoothing.lean)
   gives the required *L*<sup>1</sup> convergence for the time derivative and Hessian.
   Boundedness suffices for *L*<sup>2</sup> convergence of the gradient.
5. [`TorusLogMoments.limits`](JabinWang/TorusLogMoments.lean) supplies
   this convergence on the full interval. Restriction gives all shorter
   intervals with the same approximating sequence.

<details>
<summary>Lean example with unit reference density and zero derivative fields</summary>

The example verifies the weak derivative of the constant density against
arbitrary compactly supported tests. It then applies the growth criterion
at *A* = 0 and the chain rules in any spatial dimension.

```lean
import JabinWang

/-!
# The growth criterion for the unit reference density

Check the weak derivatives on the Euclidean cover directly and recover
the logarithmic hypotheses through the growth criterion.
-/

namespace JabinWang.Checks
open MeasureTheory

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem weak_one (v : ℝ × Cell d) :
    WeakPartial (cellTimeVolume d) (fun _ => 1) (fun _ => 0) v := by
  intro ψ hψ hs
  have hdψ : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => (1 : ℝ)) (g := ψ) (v := v) (μ := cellTimeVolume d)
    (by simp)
    (by simpa using hdψ.integrable_of_hasCompactSupport (μ := cellTimeVolume d) (hs.fderiv_apply ℝ v))
    (by simpa using hψ.continuous.integrable_of_hasCompactSupport (μ := cellTimeVolume d) hs)
    (differentiable_const _) (hψ.differentiable (by simp))
  simpa using h

example {e : Fin d → E} (he : Orthonormal ℝ e) :
    let P : ℝ → InteractionFields (Cell d) d := fun _ => ⟨0, 0, 0, 0⟩
    let R : ReferenceEquation (Cell d) E := ⟨0, 0, 0, 0, 0⟩
    TorusLogMoments (fun _ _ => 1) P e R := by
  intro P R
  refine TorusReferenceMoments.log ?_ he
  refine TorusReferenceMoments.of_growth (A := 0) (C := 0) (B := 0)
    ?_ ⟨1, zero_lt_one, fun _ => le_rfl⟩ ⟨1, fun _ => le_rfl⟩
    ⟨0, by simp [P]⟩ (fun _ => measurable_const) measurable_const
    (fun _ => measurable_const) (fun _ _ _ => rfl) le_rfl ?_ ?_
  · refine ⟨continuous_const, fun _ _ => rfl, continuous_const.locallyIntegrable,
      fun _ => continuous_const.locallyIntegrable, fun _ => continuous_const.locallyIntegrable,
      weak_one _, fun _ => weak_one _, ?_⟩
    simp [WeakPartial, P]
  · filter_upwards with s
    intro n _
    simp [P]
  · simp [R]

end JabinWang.Checks
```

</details>

### Weak tests and singular kernels

Write $`d\mu=\rho_N\,dt\,dX`$ on (0, *s*] and $v_i=\nabla\log r(t,x_i)$.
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
   *L*<sup>1</sup>, gradients in *L*<sup>2</sup>(*μ*) and Hessians in *L*<sup>1</sup>(*μ*).
3. [Pass the singular drift to the limit](JabinWang/LogTestLimit.lean).
   The divergence of the centered matrix acts on $\rho_N\nabla_i\varphi$
   by pairing the bounded matrix with the negative derivative of this
   product. Hölder's inequality controls the product of the particle score
   *u*<sub>*i*</sub> and the test gradient. [Tracing the log Hessian](JabinWang/WeakLaplacian.lean)
   and using weak differentiation on admissible gradients gives (30),
   including integrability of the Laplacian ratio.
4. [Expand the differentiated product](JabinWang/SingularMatrix.lean).
   With the density in the measure, its entries are
   $`(u_{i,\beta}-v_{i,\beta})v_{i,\alpha} +\frac{\partial_{\alpha\beta}r(t,x_i)}{r(t,x_i)}.`$

   The proof avoids division by *ρ*<sub>*N*</sub>. For (35),
   [`DoubleDivergenceFree.column`](JabinWang/DoubleDivergence.lean)
   transfers the zero double divergence identity to the reference Hessian
   by entrywise *L*<sup>1</sup> approximation.
5. [Test the vector divergences](JabinWang/WeakDivergence.lean) against the
   particle density by taking limits of gradient pairings. Combining the
   [space-time integrals](JabinWang/InteractionTime.lean) yields the
   [signed interaction](JabinWang/IntegratedInteraction.lean) of Lemmas 3
   and 4. One factor 1/*N* comes from the empirical average and one from
   the entropy normalization. For a zero-diagonal kernel, removing the
   diagonal leaves the full convolution in the centered average.

[The weak formulation checks](Checks/Theorem1Weak.lean) instantiate the full
estimate for a stationary product law and check the diagonal convention
at *N* = 1. A separate [periodic example](JabinWang/PeriodicJump.lean)
proves that the bounded potential 1/2−*x* on (0, 1], extended periodically,
has derivative *δ*<sub>0</sub>−1. Its action on $1+x-x^2$ is −1/6.
The limiting argument keeps the trace at the atom.

### Lemma 2 with the original two interactions

[**`lemma2`**](JabinWang/Lemma2.lean) starts from Definition 2 and the
compact weak reference equation. Write $S_0=\int\rho_N^0\log\rho_N^0$,
*τ* = *σ*<sub>*N*</sub> and 0 < *β* ≤ *τ*. For any essential upper bound
*M* on the Euclidean norm of the spatial log gradient, the result is

```math
H_N(s)+\beta\mathcal I_N(s)\le H_N(0)
-\int_0^s I_K(a)\,da-\int_0^s I_{\mathrm{div}\,K}(a)\,da+
C_1(s)s|\sigma-\tau|,
```

```math
C_1(s)=\frac{2S_0}{Ns\beta}+2M^2+
\frac{\|\mathrm{div}\,K\|_{\dot W^{-1,\infty}}^2}{\beta^2}
+\frac{2\|\mathrm{div}\,F\|_\infty}{\beta}.
```

Here $\mathcal I_N$ is the time integral of relative Fisher information
per particle. [The log gradient estimate](JabinWang/LogScoreBound.lean)
also supplies a bound from the lower density bound and the first weak
derivatives. No uniform bound on the time derivative is needed.
The conclusion holds almost everywhere in time for the input laws.
[`lemma2_closed`](JabinWang/Lemma2Closed.lean) selects traces and
retains the nonnegative slack from (8) on the left at every time.
The proof treats time zero separately.

Both [interaction terms](JabinWang/OriginalInteraction.lean) use the
original distributions and are individually integrable. Each empirical
row omits the diagonal before taking the regularization limit, with
normalization 1/*N*. The mean-field convolution has coefficient one.
For *i* ≠ *j*, [testing the derivative](JabinWang/PartnerAction.lean) in particle *j*
leaves the bounded weight at particle *i* untouched. The
[reversed mean cancels](JabinWang/ObservedCancellation.lean) by double
divergence on smooth approximants. This gives an
[identity with the transposed formula](JabinWang/SignedSlice.lean)
involving only first weak derivatives. Both terms are independent of
the potentials and of modifications to the input densities on null sets.

The [matched-viscosity consequence](JabinWang/Lemma2Solenoidal.lean)
removes the divergence and viscosity terms for solenoidal kernels.
[A line distribution example](Checks/Lemma2.lean) applies it where the
kernel has no integrable representative and the second derivative of the
reference lacks a uniform bound up to the initial time.

### Lemma 3 for a singular interaction with bounded divergence

*I* in [Lemma 2](JabinWang/OriginalInteraction.lean) has two terms. The
kernel acts on the reference score, and its divergence acts on the density.
[The fixed-time estimate](JabinWang/InteractionNorms.lean) bounds the
absolute value of their signed sum. For *K* the infimum Frobenius norm of
a potential of the force and *B* the essential supremum of its divergence,
let *c* be the essential infimum of the reference density, *G* the essential
supremum of the Euclidean length of its gradient, and
$`A=\sup_{1\le p<\infty}\|\nabla^2\bar\rho\|_{L^p}/p`$. Then

```math
 |I| \le \frac{\beta}{4} \mathcal I_N +
  32 e^2 \left(\frac{d^3 G^2 K^2}{\beta c^2} + \frac{K A}{c} + B\right)
  \left(H_N+\frac1N\right).
```

Here $\mathcal I_N$ is normalized relative Fisher information and
*β* > 0 is the diffusion lower bound. The proof needs *c* > 0 and finite
*A* to give a finite estimate. Having every finite Sobolev norm alone does
not bound their growth. The same file gives the essential norms for Lemma 4.

* [The score derivative](JabinWang/ScoreCoordinate.lean) and
  [the matrix calculation](JabinWang/ScoreMatrixRow.lean) perform the first
  integration by parts against the joint law.
* [The second integration by parts](JabinWang/CurvatureColumn.lean) moves
  both derivatives to the reference density in each translated column.
  [Cancellation](JabinWang/CurvatureCancellation.lean) and
  [the entropy estimate](JabinWang/CurvatureTransfer.lean) then control the
  Hessian contribution. [Lemma 3](JabinWang/Lemma3.lean) passes to the
  infimum over potentials.
* [The Sobolev version](JabinWang/Lemma3Sobolev.lean) works with prescribed
  weak derivatives and integer moments. It also gives the estimate at
  almost every time for the original representatives. A spatial exponent
  of *d*+1 suffices together with the moment condition.
* [The test force](Checks/LineCompression.lean) has a component supported
  in part on a line, with no integrable density. Its divergence is
  $2\pi\cos(2\pi x_2)$. On the same correlated two-particle law as in
  Lemma 4, [the signed interaction](Checks/LinePressure.lean) equals 1/4
  at the uniform reference. [The second example](Checks/Lemma3.lean) uses
  a nonconstant heat profile with an [exact Hessian maximum](Checks/LineCurvature.lean).

### Lemma 4 for a bounded interaction with distributional divergence

[`lemma4_sobolev`](JabinWang/Lemma4Sobolev.lean) estimates the sum *I*
of the two signed terms in Lemma 2 at a fixed time. Write *B* for a
bound on the Euclidean length of *L* and *D* for the infimum norm
of $`\mathrm{div}\,L`$ from Definition 1. Suppose the reference probability
density has a positive lower bound *c* and its weak gradient has
essential Euclidean bound *M*. For every *β* > 0,

```math
|I|\le \frac{\beta}{4}F_N +
32 e^2\left((B+D)\frac{M}{c}+\frac{d}{\beta} D^2\right)
\left(H_N+\frac{1}{N}\right).
```

Here *F*<sub>*N*</sub> is the instantaneous relative Fisher information per
particle. The particle law requires [a square integrable score and
finite entropy](JabinWang/ParticleSection.lean). No evolution equation
or exchangeability is needed. The spatial assumptions cover the case
of Lemma 4 with finite displayed coefficient. Membership in every
finite *W*<sup>1, *p*</sup> alone would not bound the gradient in *L*<sup>∞</sup>.
[The choice of representative](JabinWang/SectionRepresentative.lean)
leaves the estimate unchanged, and `ParticleTestingData.lemma4` gives
the almost everywhere in time version with the derivatives of Lemma 2.

The [exact decomposition](JabinWang/BoundedTransfer.lean) uses any
bounded potential *U* for the divergence. The difference *L*−*U* is
[solenoidal](JabinWang/SolenoidalRemainder.lean), which gives the
column cancellation after testing against the reference log gradient.
The score term involves *U* alone. [Taking the infimum](JabinWang/DiagonalPotential.lean)
keeps the Euclidean norm and requires no minimizing potential.
Neither a zero mean for *L* nor a density for its divergence is assumed.

[The two-particle check](Checks/Lemma4.lean) uses a uniform reference
and the correlated density $1-\cos(2\pi(x_1^2-x_2^2))/(2\pi)$.
The divergence is a line measure minus area measure. It has
no integrable density and [exact negative norm](Checks/JumpDivergence.lean) 1/2.
The signed interaction equals $1/(4\pi)$.

### Equation (41) and the two parts of the interaction

[Equation (41)](JabinWang/Equation41.lean) starts with the compact weak
equations, Definition 2 and finite initial entropy. One choice of the
traces and weak gradient works for every admissible kernel decomposition
and every $0<\beta\le\sigma_N$. The external field needs bounded
distributional divergence. There is no separate integrability condition
on the field.

* [The signed decomposition](JabinWang/SignedDecomposition.lean) splits
  the **distributional action** into a divergence-free part and a bounded
  velocity with the original divergence. The two applications of
  [Lemmas 3 and 4](JabinWang/SplitInteraction.lean) each spend one quarter
  of the relative Fisher term.
* [The time rate](JabinWang/TimeCurvature.lean) takes the essential time
  supremum of the spatial *L*<sup>*p*</sup> norm of the Frobenius Hessian, then the
  supremum of the ratios over real *p* ≥ 1. Its finiteness is
  [equivalent](JabinWang/CurvatureRates.lean) to the componentwise growth
  assumption. Integer exponents suffice to take a common set of good
  times. [Smooth solutions](JabinWang/SmoothCurvatureRate.lean) satisfy
  the condition automatically.
* [The integrated balance](JabinWang/SplitBalance.lean) retains the
  entropy defect from (8) divided by *N* and half of the relative Fisher
  dissipation. [The comparison](JabinWang/SplitGronwall.lean) keeps both
  and the shift 1/*N* on the left at all selected times.

[Checks](Checks/Equation41.lean) split the interaction of a line
current and a sine mode into the exact contributions 0 and 1/4.
The PDE check uses a moving heat profile in an unbounded shear and
allows either ordering of the two positive diffusivities.

### Equation (42) and Theorem 1 by Section 2.6

[The infimum is attained](JabinWang/FrobeniusAttained.lean) for every
negative Sobolev action. The proof takes a common weak *L*<sup>2</sup> limit of
the entries of a sequence of potentials. A [localized quadratic
inequality](JabinWang/WeakSquareBound.lean) preserves the joint
Frobenius bound. This gives the [centered decomposition](JabinWang/FrobeniusSplit.lean)
with bounded part of Euclidean norm at most 2*D* and remainder of
negative norm at most $K_0+2dD$. Here *K*<sub>0</sub> and *D* are the infimum
norms of the original kernel and its divergence.

For $K=K_0+D$, [equation (42)](JabinWang/Equation42.lean) has the single
coefficient $M(K+K^2)$. The [explicit constant](JabinWang/SplitConstant.lean)
uses dimension, the diffusion floor, normalized initial Boltzmann
entropy, the divergence of the drift, the density lower bound, the
gradient supremum and the Hessian rate. It is independent of the kernel.

* [Theorem 1 with dissipation](JabinWang/Theorem1Split.lean) keeps the
  shift, the normalized entropy defect and the integrated Fisher term.
* [The extended KL estimate](JabinWang/Theorem1SplitKL.lean) covers
  infinite initial relative entropy. It holds for every time of the
  selected versions and almost every time of the original densities.
  [Continuous input traces](JabinWang/SplitContinuous.lean) give the
  bound for the original densities on the whole closed interval.

[The heat profile check](Checks/Theorem1Split.lean) proves *K* = 1/2
and $K+K^2=3/4$ for the line interaction. The reference is nonconstant,
the external field is outside *L*<sup>2</sup>, and relative entropy is strictly
positive with a finite upper bound.

### Theorem 1 without a Hessian rate

[Theorem 1 on the given densities](JabinWang/Theorem1Original.lean)
uses the two Frobenius infimum norms, the compact PDEs, Definition 2
and the stated Sobolev hypotheses. In fact one finite embedding
exponent suffices. The result does not assume finite initial entropy.
It holds at almost every time, and at every time for continuous input
traces. [The selected versions](JabinWang/Theorem1SplitW1KL.lean)
satisfy the estimate on the closed interval.

For finite initial entropy the [real comparison](JabinWang/Theorem1SplitW1.lean)
gives both (42) and the exponential bound. With *H* the entropy per
particle, $\mathcal D$ the defect in (8), *I* the integrated relative
Fisher information and *K* the sum of the two kernel norms, the latter
reads

```math
 H(s)+\frac{\mathcal D(s)}{N}+\frac{\beta}{2} I(s)+\frac1N
 \le e^{M(K+K^2)s}
 \left(H(0)+\frac1N+M(1+s(1+K^2))|\sigma-\sigma_N|\right).
```

The same traces work for all $0<\beta\le\sigma_N$. A positive lower
bound *c* on the reference and its uniform spatial Lipschitz bound
suffice. Set $`L=\|\nabla\bar\rho\|_\infty/c`$, using the Euclidean
gradient norm. For equal diffusivities, [the coefficient](JabinWang/FirstOrderPolynomial.lean)
is the maximum of $96e^2d^2L^2$ and $64e^2(d^3 L^2+d)/\beta$.
As in Remark 2, it is independent of the external field.
For different diffusivities also take the maximum with
2*E*<sub>0</sub>/*β*, $`2L^2+2\|\mathrm{div}\,F\|_\infty/\beta`$ and
1/*β*<sup>2</sup>, where *E*<sub>0</sub> is initial Boltzmann entropy per particle.

* [Weak integration by parts](JabinWang/ReferenceScoreObservation.lean)
  gives zero total mean for the transposed kernel. The [row and column
  cancellations](JabinWang/ScoreRowsCenter.lean) now depend only on a
  bounded log gradient and the reversed rows.
* [The matrix estimate](JabinWang/SignedMatrixRows.lean) uses both
  concentration theorems. [The velocity estimate](JabinWang/SignedVectorRows.lean)
  has no scalar remainder. [Their sum](JabinWang/FirstOrderInteraction.lean)
  controls the absolute value of the actual distributional interaction,
  and [the time estimate](JabinWang/FirstOrderSlab.lean) uses its
  original weak representatives.
* [The lacunary test](Checks/Theorem1SplitW1.lean) proves both the
  failure of the second-order hypothesis and the quantitative comparison
  for a time-dependent reference and a singular line interaction.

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
the reference density is handled explicitly. For a component *V* bounded
by *B*, subtracting its row mean gives an expected squared empirical mean
averaged over particles of at most $(4eB)^2(H_N+1/N)$. For a doubly centered
kernel with envelope norms bounded by *pD*, the absolute value of its
expected average over ordered pairs is at most $8e^2D(H_N+2/N)$. Both
bounds include the diagonal and allow zero coefficients.

### Deriving the estimates from fields

The [field version](JabinWang/Theorem1Fields.lean) works on a normalized
base space, with an orthonormal family of *d* coordinate directions.
[InteractionFields](JabinWang/KernelReduction.lean) contains the matrix
potential *V* of the divergence-free part, the bounded vector part *U*,
and the gradient and Hessian of the reference density as input fields.
Here *k* bounds each component of *V* and *U*, including diagonal values.
Choosing *U* itself as the bounded representative in (38) makes the
second term of that decomposition zero.

- [Bessel's inequality](JabinWang/ReferenceRatios.lean) and the
  [weighted Young estimate](JabinWang/ScoreFluctuation.lean) allocate a
  quarter of the Fisher dissipation to each of the two score terms.
- [Fubini and the change of density](JabinWang/HessianCancellation.lean)
  turn the uncentered identity $`\int V(x,y):\nabla^2 r(x)\,dx=0`$ for
  every *y* into the column cancellation in (35). The
  [tensor kernel](JabinWang/TensorKernel.lean) has both cancellations
  and an explicit envelope for Theorem 4.
- [Spatial and space-time Fisher information](JabinWang/FisherTime.lean)
  agree after integration in time. The [coordinate bounds](JabinWang/FieldScores.lean)
  control the reference score and empirical potential. The
  [energy estimate](JabinWang/ScoreBudget.lean) gives (9) from (8)
  and the weak divergence pairing, then bounds the viscosity term in (31).

For the alternative Hessian growth estimate, let *r* ≥ *c* > 0, let
*G* bound each gradient entry and *pA* bound the
*L*<sup>*p*</sup> norm of the sum of absolute Hessian entries for every positive
integer *p*. Set *g* = *G*/*c* and $a=\max(1,1/c)A$. If *β* > 0 bounds
particle diffusivity from below, *E*<sub>0</sub> bounds the initial entropy per
particle, and *D* bounds the external divergence, the proof uses

```math
M=\max\left\{
\frac{2E_0}{\beta}+2d^2g^2+\frac{d^2}{\beta^2}+\frac{2D}{\beta},
\quad
\frac{16e^2}{\beta}(d^3g^2+d)+32e^2a
\right\}.
```

For this estimate the kernel decomposition multiplies the displayed
constant by 16. As in Remark 2, the [equal-diffusivity estimate](JabinWang/Theorem1AE.lean)
uses *D* = 0 in this formula when *σ*<sub>*N*</sub> = *σ*. The Fisher estimate
still uses the true divergence bound. Its contribution to the entropy
comparison is multiplied by $|\sigma-\sigma_N|$ and vanishes before
Gronwall's inequality. The final constant is independent of *N* when
the input bounds are uniform.
The [field tests](Checks/Theorem1Fields.lean) check the column cancellation
and instantiate the theorem for a stationary product law with a nonzero
constant matrix potential. [Other tests](Checks/Theorem1.lean) cover a
point mass against a uniform binary product law and a zero envelope.

### Scope of the weak formulations

The [reference source](JabinWang/ReferenceSource.lean) uses the
convolutions of *K* and $`\mathrm{div}\,K`$, the spatial Hessian
trace and a bounded representative of the distributional divergence
of *F*. The [first-order size](JabinWang/FirstOrderSize.lean) is
determined from the density. The only external norm in the final
constant is the bound on $`\mathrm{div}\,F`$.

- **Meaning of the weak drift.** The main result requires finite actions
  of the weak divergence and the regular particle current, as detailed
  [above](#external-divergence-and-the-particle-current). It has no
  separate boundedness assumption on *F* or $F\cdot\nabla r$ and no
  square-integrability assumption on *F*(*x*<sub>*i*</sub>) under the particle law.
  A divergence bound by itself gives no control of a divergence-free
  component. The proof uses existence of the weak integrals in (6).
  It does not cover an interpretation of the particle current solely
  by a renormalized distributional pairing.
- **Sobolev regularity.** The main theorem uses a single finite power.
  The stronger bound $`\sup_{p\ge1}\|\nabla^2 r\|_{L^\infty_t L^p_x}/p <\infty`$ occurs only in the alternative proof. Membership for each
  finite *p* alone does not imply that bound.
- **Particle equation.** The [space-time formulation](JabinWang/SpaceTimeParticle.lean)
  requires interval integrability of the scalar drift for each smooth
  periodic test. Its scalar time cutoff vanishes at the terminal time.
  The singular products in (6) and (8) use the off-diagonal limit
  [specified above](#particle-interactions-in-equations-6-and-8).
  Independence of the bounded split is proved for the test families
  used in the estimate. The [local version](#compactly-supported-time-tests)
  uses the same convention for singular products and requires the
  regular current only on tests supported before *T*.

For a [uniform reference](Examples/UniformReference.lean) and zero
divergences, the proof gives $H_N(t)\le H_N(0)$ at every time without
an external velocity bound. The argument uses (8) directly and passes to
the continuous particle law. The [alternate drift hypotheses](Examples/UnboundedField.lean)
remain available. To check either specialization separately, run the corresponding command below.

```sh
lake env lean Examples/UnboundedField.lean
lake env lean Examples/UniformReference.lean
```

## Section 2.2 and Proposition 3

[**`proposition3`**](JabinWang/Proposition3.lean) gives the universal
constants *C*<sub>1</sub> = 4 and $C_2=\sqrt{2}$. For any probability law *μ*,
*N* > 0 and measurable test $|\varphi|\le1$ almost everywhere for *μ*,

```math
\mathbb E_{\mu^{\otimes N}}
\exp\left(\frac{N}{4}(\mu_N(\varphi)-\mu(\varphi))^2\right)
\le\sqrt{2}.
```

The proof combines Hoeffding's lemma, independence and
[a Gaussian integral](JabinWang/GaussianMoment.lean). The sampling law
determines which representatives of the test are equivalent. This
matters for atomic laws. [The empirical measure](JabinWang/Empirical.lean)
counts repeated observations with their multiplicities.

[**`theorem4_empirical`**](JabinWang/Partition.lean) expresses Theorem 4
as the bound on *Z*<sub>*N*</sub> in (27). A measurable interaction is integrable
against each empirical product law. All *N*<sup>2</sup> ordered pairs enter.
If two kernels agree almost everywhere under $\mu\otimes\mu$ and one
adds *a* to the diagonal almost everywhere under *μ*, then
the [partition function](JabinWang/EmpiricalDiagonal.lean) gains a factor *e*<sup>*a*</sup>.
For an atomless law on $\mathbb R$, the [diagonal example](Checks/Empirical.lean)
is doubly centered and gives *Z*<sub>*N*</sub> = *e*<sup>*a*</sup> at every positive particle count.

### The large deviation minimum

[**`theorem4_deviation`**](JabinWang/Deviation.lean) proves *m*<sub>0</sub> = 0
and uniqueness of the minimizer under the row hypotheses of Theorem 4.
The infimum is over **all probability measures**. In
[`deviationFunctional`](JabinWang/DeviationMinimum.lean) the value
is +∞ whenever $D(\nu\mid\mu)$ is infinite. At finite
entropy [the envelope is integrable](JabinWang/TiltedEnvelope.lean)
under *ν*, and double cancellation gives

```math
\Phi(\nu)=\int K\,d\nu^{\otimes 2}
=\int K(x,y)\,(\nu-\mu)(dx)\,(\nu-\mu)(dy).
```

The [product law comparison](JabinWang/PopulationEntropy.lean)
bounds $|\Phi(\nu)|$ by $`8e^2B\,D(\nu\mid\mu)`$. The proof applies
the particle entropy inequality to independent samples from *ν*,
keeps the [diagonal correction](JabinWang/TiltedPairs.lean), and
passes to the limit. Theorem 4's smallness hypothesis gives $8e^2 B<1$.

For a bound $|K|\le B$ almost everywhere under $\mu^{\otimes 2}$,
[two applications of Pinsker](JabinWang/BoundedDeviation.lean)
give $`|\Phi(\nu)|\le 2B\,D(\nu\mid\mu)`$. This proves *m*<sub>0</sub> = 0
for *B* ≤ 1/2 and uniqueness for *B* < 1/2.
[Changing the kernel on an atomless diagonal](Checks/Deviation.lean)
can change every *Z*<sub>*N*</sub> while leaving this minimum unchanged.

### A quantitative limit in (27)

[**`theorem4_partition_limit`**](JabinWang/PartitionLimit.lean) gives
an additional consequence of the hypotheses of Theorem 4. The paper
discusses the limit in Section 2.2. The proof here uses the word
expansion, with no continuity assumption on the interaction. It also
works with an envelope *g* of growth coefficient *B* whenever
$r=4e^2B<1$.

For order *p*, let *P*<sub>*p*</sub> consist of pairs of words *I*, *J* of length
*p* on *p* labels such that each label occurs exactly twice among the
2*p* endpoints. A self-interaction uses two endpoints. With independent
*X*<sub>*i*</sub> of law *μ*, the series below converges absolutely.

```math
Z_\infty=\sum_{p\ge0}\frac{1}{(p!)^2}
\sum_{(I,J)\in P_p}\mathbb E\!\left[\prod_{j=1}^p
K(X_{I_j},X_{J_j})\right],
\qquad
|Z_N-Z_\infty|\le\frac{2+2r+8r^2}{N(1-r)^3}.
```

- [Group words by their support](JabinWang/WordIntegral.lean).
  Double cancellation leaves at most *p* labels. The contribution
  using *q* labels has a factor $\binom Nq$ from choosing the labels.
- [Control the lower orders](JabinWang/SupportScale.lean) by comparing
  binomial coefficients at *N* and 2*p*<sup>2</sup>+1. In the leading order,
  full support forces [a pairing](JabinWang/PairedWords.lean).
  The two factorials come from the Taylor expansion and the
  ordering of the labels.
- [Integrate the signed exponential series](JabinWang/PartitionSeries.lean).
  The [error](JabinWang/PartitionCoefficient.lean) at order *p* is at
  most $(6p^2+2)r^p/N$. [Summing it](JabinWang/PartitionRate.lean)
  gives the displayed bound.
- [Jensen's inequality](JabinWang/PartitionLower.lean) gives
  $`Z_N,Z_\infty\ge\exp(\int K(x,x)\,d\mu(x))`$.
  [The diagonal calculation](Checks/Partition.lean) verifies that the
  pairing series recovers *e*<sup>*a*</sup> for the atomless example above.

### The threshold for a sign interaction

Let $K(x,y)=b\varphi(x)\varphi(y)$ with *b* ≥ 0 and
*φ* a symmetric sign. The [torus example](Checks/SignPartition.lean)
uses the two half cells. Both cancellations hold and $|K|=b$.
[A biased sign](JabinWang/SignTilt.lean) of mean *a* has entropy
$((1+a)\log(1+a)+(1-a)\log(1-a))/2$ and interaction *ba*<sup>2</sup>.
For *b* > 1/2 a sufficiently small bias gives
[a strictly negative variational value](JabinWang/SignMinimum.lean).
Together with the lower bound above, *m*<sub>0</sub> = 0 exactly for *b* ≤ 1/2.

The [Gaussian representation](JabinWang/SignGaussian.lean) gives
$`\sqrt\pi Z_N=\int_{\mathbb R} e^{-t^2}\cosh(2t\sqrt{b/N})^N\,dt`$.

- For $0\le b<1/2$, [the exact limit](JabinWang/SignSubcritical.lean)
  is $1/\sqrt{1-2b}$ and is an upper bound at each positive *N*.
  Where the pairing series applies it sums to the same value.
- For *b* ≥ 1/2, [the partition functions tend to infinity](JabinWang/SignCritical.lean).
  At *b* = 1/2 the lower bound $2e^{-1}N^{1/4}/\sqrt\pi$ holds even
  though the variational minimum is zero.

### An empirical consequence of Theorem 1

[**`corollary1_empirical`**](JabinWang/EmpiricalChaos.lean) gives uniform
convergence for bounded empirical tests under the hypotheses of
Corollary 1 without symmetry. In detail, [the entropy inequality](JabinWang/EmpiricalTest.lean)
and Proposition 3 give

```math
\sup_{|\varphi|\le1}
\mathbb E_{\rho_N}\left[(\mu_N(\varphi)-\bar\rho(\varphi))^2\right]
\le 4\left(H_N+\frac{\log\sqrt{2}}{N}\right).
```

The test is deterministic and may vary with time and *N*. The supremum
over tests is outside the expectation. [The closed interval supremum](JabinWang/EmpiricalTrace.lean)
equals the original essential supremum in time for finite initial
entropy. The bound $H_N\le C/N$ gives a uniform mean square rate of
$4(C+\log\sqrt{2})/N$.

## Theorem 2 and vanishing viscosity

### Weak Sobolev data for both classes of kernels

[theorem2](JabinWang/Theorem2.lean) proves (16) on a fixed interval
[0, *T*] for the two velocity classes and every $\sigma,\tau=\sigma_N\ge0$.
Let *R* = *A*+*L* be the sum of the velocity and divergence bounds and
$H_s=H_N(\rho_N\mid r^{\otimes N})(s)$. For almost every *s*,

```math
H_s\le e^{U R s}
  \left(H_0+\frac1N+U(1+R s)|\sigma-\tau|\right).
```

The explicit positive constant *U* depends on the dimension, *T*,
*σ*, the essential bound on $`\mathrm{div}\,F`$, and three
uniform spatial bounds on the reference. They are an upper bound *B*
on *r*, a bound *J* on the *W*<sup>1, ∞</sup> norm of $\log r$, and a
bound *M* for the [weighted Hessian moments](JabinWang/InviscidHessian.lean)

```math
\left\|\sum_{i,j}|\partial_i\partial_j\log r|\right\|_{L^n(r\,dx)}
  \le n M,\qquad n=1,2,\ldots .
```

The derivatives are weak derivatives on almost every time slice.
All norms are evaluated before choosing *N*, *τ* or the particle
solution. The bound on $\nabla r$ in the first-order Sobolev data
does not enter *U*. No separate initial entropy bound is used.
The [time-horizon example](Checks/ViscosityTime.lean) explains the
dependence on *T* in the viscosity error.

The density starts with a zero lower bound. Its continuous version
has [lower bound](JabinWang/InviscidLogLower.lean) *e*<sup>−*J*</sup> by unit
mass and the intermediate value theorem, even with Lean's convention
$\log 0=0$. [Weak derivative uniqueness](JabinWang/InviscidLogGradient.lean)
then identifies the density gradient with $r\nabla\log r$.
[theorem2_bounded_log](JabinWang/Theorem2.lean) drops the Hessian
assumption for bounded velocities. With an independent positive lower
bound, [theorem2_hessian](JabinWang/Theorem2Hessian.lean) uses the
first weak derivative bound on *r* directly.

### Theorem 2 at every time

[theorem2_closed](JabinWang/Theorem2Closed.lean) chooses a continuous
reference before the particle number or diffusivity is specified.
For finite initial absolute entropy, apply
[ClosedFamily.apply](JabinWang/InviscidClosedFamily.lean) to a weak
solution. It supplies jointly measurable probability densities with
the same initial law and the same laws at almost every time. These
densities satisfy the original equation and (8), (15) and (16) at
**every** time in [0, *T*]. The comparison also retains the quadratic
viscosity error when *τ* > 0 and the equal-diffusivity estimate when
*τ* = *σ*, including zero. The first-order bounded case and the
weighted versions are in the same file.

The [particle selection](JabinWang/InviscidSelection.lean) is independent
of the reference. [ClosedFamily.bounds](JabinWang/InviscidClosedFamily.lean)
works with any such selection. Both entropy and marginal error suprema
on [0, *T*] equal the corresponding original essential suprema.
For ordinary and transposed interactions,
[time cutoffs](JabinWang/InviscidJointSource.lean) give the essential
setwise limits on [0, *T*). The last law is an essential cluster law.
The [energy argument](JabinWang/InviscidClosedEnergy.lean) uses the
continuity of both integrated divergence and weighted Fisher information
up to *T*. At zero diffusivity it requires no finite Fisher integral.

[ClosedFamily.continuous](JabinWang/InviscidRawTraces.lean) gives the
bounds for the original values when the reference is continuous and
the particle law is weakly continuous. A [heat flow against a corner
profile](Checks/CornerClosed.lean) tests this case. In a [singular
vortex example](Checks/VortexTerminal.lean), changing the last density
to a product of normalized entropy two preserves the compact equation
and almost everywhere dissipation. The selection recovers the uniform
law even at *T*.

### Particle construction and stability for both velocity classes

[EssentialKernel.solution](JabinWang/InviscidProductSolutions.lean)
constructs particle solutions with **positive** diffusion for both kernel
classes in Theorem 2. It accepts any initial probability density of finite
entropy. It assumes bounded *F* and bounded divergence for the construction.
The solutions satisfy (6) by ordinary absolutely integrable pair terms,
have continuous joint traces, satisfy the entropy inequality at every time,
and preserve exchangeability of the initial law.

The proof [centers the kernel](JabinWang/KernelCentering.lean).
For an odd velocity the inverse-distance estimate gives the weak
*L*<sup>*d*</sup> hypothesis of Proposition 2 and the mean is zero. For a bounded
velocity with mean *m*, replace *K* by *K*−*m* and add
$((N-1)/N)m$ to the external field. This [exact correction](JabinWang/ConstantParticleDrift.lean)
accounts for the omitted diagonal in (6). It is zero at *N* = 1.
Both divergences are unchanged.

[theorem2_product_limit](JabinWang/Theorem2ProductLimit.lean) starts
these laws from $r_0^{\otimes N}$. For any positive $\nu_N\to\sigma\ge0$
it gives a continuous reference *u*, a single constant *C* and
[uniform bounds](JabinWang/InviscidProductRates.lean) on [0, *T*].
With $\delta_N=1/N+|\sigma-\nu_N|$ they are
```math
 H_N\le C\delta_N,\qquad
 \|p_{N,m}-u^{\otimes m}\|_1\le\sqrt{2mC\delta_N},\qquad
 \mathbb E|\langle\mu_N-u,\phi\rangle|^2
 \le 4(C+\log\sqrt{2})\delta_N,\quad |\phi|\le1.
```
The marginal bound is for 1 ≤ *m* ≤ *N*. It yields uniform convergence
for growing orders with $m_N\delta_N\to0$. For bounded velocities and
a positive lower bound, `theorem2_bounded_product_limit` uses just one
weak derivative of the reference.

[theorem2_stability](JabinWang/Theorem2Stability.lean) compares two
solutions *u*, *v* of the reference equation at diffusivities *τ*, *σ*.
Take *R* = *A*+*L*, let *G* bound the score of *v*, and let *U* be its
`hessianCoefficient`. If *τ* > 0, the quadratic comparison gives
```math
 D(u_t\mid v_t)\le e^{URt}\left(D(u_0\mid v_0)
      +\frac{(\sigma-\tau)^2}{4\tau}G^2t\right).
```
When *τ* = *σ* = 0 the error term is zero. Indeed the cost at
*σ* = 0 is *ν*<sub>*N*</sub>/4 before taking the limit. The linear comparison
also covers *τ* = 0 < *σ*. In particular `theorem2_uniqueness`
includes zero diffusion. The bounded case again admits first-order
data. For [given particle solutions](JabinWang/InviscidStability.lean)
the proof works with bounded divergence alone and allows nonsymmetric
initially chaotic laws. The proof that [constructs the sequence](JabinWang/InviscidProductFamily.lean)
uses bounded *F* and takes $\nu_N=\tau+1/(N+1)$.

### Reference solutions with vacuum and integrable kernels

The [direct comparison](JabinWang/Theorem2Energy.lean) is an additional
result for equation (2). Take two given `W1Reference` solutions *u*, *v*
with viscosities *τ*, *σ* ≥ 0, density bounds *B*, *B*<sup>′</sup> and spatial
derivative bounds *C*, *C*<sup>′</sup>. They satisfy the weak `FunctionFluxEquation`
with the same external field and interaction. Only bounded divergence
is imposed on the external field in the sense described above. It
suffices that each *K*<sub>*j*</sub> and $`D=\mathrm{div}\,K`$ belong to *L*<sup>1</sup>.
The densities may vanish.

The [continuous representatives](JabinWang/EnergySelection.lean)
satisfy the same weak equations. Put *G* = *dC*, $G'=dC'$ for their
derivative bounds, $E(t)=\int |u_t-v_t|^2$ and
```math
 A=\|\mathrm{div}\,F\|_\infty+B\|D\|_1+
 2\left(G'\sum_j\|K_j\|_1+B'\|D\|_1\right).
```
For every 0 ≤ *t* ≤ *T* the [energy estimate](JabinWang/EnergyEstimate.lean) gives
```math
 E(t)\le e^{At}E(0)+d\,\Phi(A,t)\,\varepsilon,\qquad
 \Phi(A,t)=\int_0^t e^{As}\,ds .
```
One can use $\varepsilon=2(\sqrt\tau-\sqrt\sigma)^2 GG'$ or,
for *τ* > 0, $\varepsilon=(\sigma-\tau)^2(G')^2/(2\tau)$.
The [diffusion bounds](JabinWang/EnergyDiffusion.lean) apply to the same
pair of representatives. With positive lower bounds *c*, *b*,
[entropy comparison](JabinWang/EnergyEntropy.lean) follows by using
$2\max(B,B')D_{\rm KL}(u_0\mid v_0)$ in place of *E*(0) and dividing
the right hand side by $2\min(c,b)$.

The [balance law](JabinWang/EnergyBalance.lean) follows by averaging
in time and using the difference of the two densities as a spatial
test. [Integration by parts](JabinWang/EnergyTransport.lean) removes
the common drift from the interaction difference. The remaining
terms use [Young's inequality](JabinWang/EnergyYoung.lean).
`theorem2_weak_uniqueness` applies to both kernel classes in Theorem 2.
`integrable_kernel_uniqueness` gives equality almost everywhere for
the input functions and pointwise on the closed interval for continuous inputs.

For a family with uniform bounds and *τ*<sub>*n*</sub> → *σ*, convergence
of the initial data in *L*<sup>2</sup> implies [uniform convergence in time](JabinWang/EnergyUniform.lean)
of the squared error. For any 0 < *δ* ≤ 1 a [translated cube estimate](JabinWang/EnergySpace.lean)
gives $|u_t(x)-v_t(x)|\le (G+G')\delta+\sqrt{E(t)/\delta^d}$.
Hence `integrable_kernel_limit` gives uniform convergence on the entire
closed space-time slab, including at zero limiting viscosity.

The [vacuum example](Checks/VacuumShear.lean) has an external field and
an interaction component both outside *L*<sup>2</sup>. The [initial density](Checks/VacuumProfile.lean)
$1+\cos(2\pi x_2)$ vanishes on $x_2=1/2$. The inviscid solution has
no positive essential lower bound at any time. The check proves its
uniqueness in this class and uniform convergence of the viscous profiles.

### A joint limit for periodic vortex laws

[theorem2_product_vorticity](JabinWang/VortexProductEstimates.lean)
takes a smooth periodic solution *r* of (4) on the square torus with
mass one, a positive lower bound on [0, *T*], circulation Γ and
viscosity *σ* ≥ 0. The [logarithm and Hessian bounds](JabinWang/InviscidSmoothSlab.lean)
come from smoothness and positivity on this slab. For each *N* ≥ 1 and
*τ* > 0 there exists a [particle law](JabinWang/VortexProductLaw.lean)
with initial density $r(0)^{\otimes N}$ and kernel `biot Γ`. Its weak
equation and entropy inequality use the same gradient. Every such law
satisfies the following bounds with one *C* > 0 independent of *N*, *τ*.
Write $\delta=1/N+|\sigma-\tau|$.

* The supremum of normalized relative entropy on [0, *T*] is at most *Cδ*.
* The supremum of the *L*<sup>1</sup> error for any *m* distinct labels is at most
  $\sqrt{2mC\delta}$.
* The supremum of the mean squared empirical error over measurable tests
  bounded by one is at most $4(C+\log\sqrt{2})\delta$.

[vortex_limit](JabinWang/VortexVanishingViscosity.lean) constructs a sequence
of these solutions for **any** positive *τ*<sub>*N*</sub> → *σ*, including
*σ* = 0. Entropy and empirical risk tend to zero uniformly in time.
The same holds for the marginal error when $m_N\delta_N\to0$.

### Weighted moments in Remark 7

[Theorem 2 under moment assumptions](JabinWang/Theorem2Moments.lean)
allows different diffusivities, including a zero particle viscosity.
The [reference data](JabinWang/MomentReference.lean) consist of
measurability, periodicity, nonnegative probability densities, the weak
identity $\nabla r=r s$, and two linear moment bounds under $`r\,dx`$.
At integer order *n* ≥ 1 the score has norm at most *nG* and the
logarithmic Hessian has norm at most *nM*, with sums of absolute
values for both fields. The time slices need only satisfy these
hypotheses almost everywhere.

* [Weighted Jensen inequality](JabinWang/ScoreAveragePower.lean).
  Mollify the density and add a positive constant. For every integer
  order the integral of the power of the new score against the new
  density is at most the original one. The extra constant acts as
  weight at score zero. No division by the input density is needed.
* [Density bounds](JabinWang/ScoreDensityRange.lean).
  Apply the root estimates to the smooth positive densities and take
  limits. Both the positive floor and the ceiling depend only on *d*, *G*.
* [Gradient bound](JabinWang/ScoreLogBound.lean).
  The floor transfers Hessian moments to volume. The periodic derivative
  of $\log r$ has mean zero, so integration of the one-sided inequality
  of Lemma 5 bounds this derivative everywhere for its continuous
  representative. [Exponentiation](JabinWang/ScoreExponential.lean)
  gives the weak density gradient.

Consequently the constants in `theorem2_moments` and
`theorem2_moments_closed` depend on the reference only through *G*, *M*.
The corollary `remark7_torus` uses the weak logarithmic derivatives
of a nonnegative Lipschitz reference. The [vortex check](Checks/VortexScoreMoments.lean)
permits a corner in the score, a singular velocity and all particle
viscosities. The [corresponding Theorem 1](JabinWang/Theorem1ScoreMoments.lean)
uses the full negative Sobolev kernel assumptions and a positive
particle diffusion floor. The constants from the moments can be large.
These results concern the torus, where the argument for the density
floor uses compactness.

### Comparing the two reference hypotheses

[The equivalence](JabinWang/TorusReferenceMomentsIff.lean) concerns a
normalized reference density. There exist finite weighted score and
logarithmic Hessian growth rates precisely when the following hold.

* The density has a positive essential lower bound.
* It satisfies the spatial Sobolev hypothesis in Theorem 1.
* The uniform Hessian rate $`\sup_{p\ge1} \|D^2r\|_{L^\infty_t L^p_x}/p`$
  is finite.

The two directions use a [weak product rule](JabinWang/TorusWeakProduct.lean)
and [weak differentiation of the logarithm and reciprocal](JabinWang/TorusWeakChain.lean).
In the forward direction, the [rate estimate](JabinWang/MomentTorusRegularity.lean)
uses the canonical Hessian. The proof passes from integer moments
to each real exponent and allows separate exceptional time sets.
Conversely, the [weighted estimate](JabinWang/DensityLogCurvature.lean)
uses the positive floor to control the reciprocal. In the presence of
equation (2), `momentReference_iff_flux` derives conservation of mass
and uses just one Sobolev exponent with the componentwise Hessian rate.

The [stationary vortex check](Checks/VortexCurvature.lean) applies both
proofs of Theorem 1 to the same pair of laws at every time. The KL
divergence is strictly positive, the logarithmic gradient has a corner,
and neither component of the velocity is square integrable. The two
bounds can be combined by taking their minimum.

### Equal diffusivities and Remark 6

[remark6_log](JabinWang/Remark6Log.lean) starts with nonnegative
first-order data, the reference equation and the weighted moment bounds
*G*, *M* on the weak gradient and Hessian of $\log r$. If *τ* = *σ*,
including *τ* = *σ* = 0, the result is

```math
H_s+\frac1N\le e^{U R s}\left(H_0+\frac1N\right).
```

Here *U* depends only on $d,B,G,M$. Neither the initial entropy nor
the external field nor the horizon enters this rate. Bounded kernels
need only *d*, *G* and no Hessian assumption. The
[quadratic estimate](JabinWang/Theorem2Weighted.lean) keeps the same
coefficient for *τ* > 0, with an additional term
$\frac{(\sigma-\tau)^2}{4\tau}D^2s$ inside the parentheses, where
*D* bounds the score. The proof computes *D* from the first-order
Sobolev data and a positive lower bound depending only on *d*, *G*.

The argument recovers this lower bound in four steps.

1. [Locality of weak derivatives](JabinWang/WeakPartialLocality.lean)
   and [truncation of the logarithm](JabinWang/WeakScoreProduct.lean)
   give $`\nabla r=r\,s`$ for $s=\nabla\log r$. At zeros the density
   derivative vanishes. [remark6](JabinWang/Remark6.lean) can also
   start directly with this integration-by-parts definition of the score.
2. [Adding a positive constant](JabinWang/RootRegularization.lean)
   contracts all weighted score moments. For *u* = *r*+*ε* the
   [root identity](JabinWang/InviscidRootMoment.lean) gives
   $\int|\nabla u^{1/n}|^n=n^{-n}\int u|\nabla\log u|^n\le G^n$.
3. [Local oscillation](JabinWang/InviscidRootOscillation.lean) is at
   most 1/4 on balls of a common radius for every *n* ≥ *d*+1.
   Unit mass supplies a point with *r* ≥ 1/2.
   On a [chain of short segments](JabinWang/RootChain.lean),
   doubling the root order at each step restores the bound 1/2.
4. [The resulting floor](JabinWang/RootFloor.lean) is uniform in
   *ε*. [WeightedScoreSlice.lower](JabinWang/WeightedScoreSlice.lean)
   removes the shift and gives the lower bound everywhere on the
   continuous representative.

[WeightedVortex](Checks/WeightedVortex.lean) checks one coefficient
simultaneously for all horizons and particle counts for the stationary
vortex reference. The same file proves that the smooth probability
density $1-\cos(2\pi x_2)$ admits no finite weighted score growth
constant.

### Lemma 5 and the odd singular interaction

[Lemma 5](JabinWang/Lemma5Real.lean) holds for every real *q* > *d*
in positive dimension. The theorem constructs a continuous representative
from weak derivatives in *L*<sup>*q*</sup>. Its oscillation between two points is
bounded by their torus distance times the *q*-th root of the
[centered maximal function](JabinWang/MorreyCentered.lean) of the
*q*-th power of the gradient size at the first point, with an explicit
constant depending on *d* and *q*. The extended inequality holds for
every pair. The [weak type estimate](JabinWang/MorreyCenteredWeak.lean)
with constant 44<sup>*d*</sup> covers all positive radii on the periodic cover.
It gives the finite real inequality for almost every first point and
all second points simultaneously. A [corner profile](Checks/MorreyCorner.lean)
tests *q* = 5/2 in dimension two, including the nondifferentiable point.

For the interaction estimate we use the [special case](JabinWang/Lemma5.lean)
*q* = *d*+1. The proof compares [successive smoothings](JabinWang/MorreyStep.lean)
at radii $2^{-(d+1)k}$ and [sums the increments](JabinWang/MorreyLocal.lean).
A [covering estimate](JabinWang/MorreyCover.lean) and
[local power comparison](JabinWang/MorreyPower.lean) control the
[distribution of the slope](JabinWang/MorreyDistribution.lean).
The resulting moment bound grows linearly in the order.

The dependence on *q* in Lemma 5 is necessary.
The [two-dimensional examples](JabinWang/Lemma5Sharp.lean) are sums of
*n* nested periodic cones. They have oscillation *n*, yet the
[gradient integral](JabinWang/MorreyNearCritical.lean) of order *q* is
at most 128*n* for $2\le q\le2+1/(n+2)$. The weak type bound supplies
an anchor where the maximal function is small, even if one discards an
arbitrary null set. Consequently [every admissible constant](JabinWang/MorreyConstantLower.lean)
satisfies $(q-2)^{-1}<3+10^6 C_q^2$ for *q* > 2, and no finite constant
works for *q* = 2. The numerical factor is a coarse bound. The interaction
argument already fixes *q* = *d*+1 and needs no uniformity as *q* decreases
to *d*.

For the score, the proof [constructs continuous representatives](JabinWang/InviscidHessian.lean)
and [identifies them](JabinWang/InviscidSlopeSlice.lean) with jointly
measurable limits. No jointly measurable choice of the supplied
Hessian or of a majorant for the slope is required. The
[entropy estimate](JabinWang/InviscidEntropyWeight.lean) controls the
[averaged majorants](JabinWang/InviscidSlopeWeight.lean) under the
particle law. [Convergence of the odd pairs](JabinWang/InviscidSlopeLimit.lean)
uses the antisymmetrized sum through both limits in the
[logarithmic test](JabinWang/InviscidOddLog.lean).

[VortexWave.comparison](Checks/VortexComparison.lean) uses a stationary
density proportional to $\exp(a|a|)$, where $a=\sin(2\pi x_2)$.
Its [vertical score has a corner](Checks/VortexProfile.lean).
The [weak equation](Checks/VortexBalance.lean) follows from transverse
reflection. Both components of the vortex lie outside *L*<sup>2</sup>, and its
values at the pole violate pointwise oddness. The estimate applies for
all particle counts at zero viscosity.

### A first-order reference for bounded velocities

[theorem2_bounded](JabinWang/Theorem2Bounded.lean) proves the finite-horizon
estimate for essentially bounded *K* and $`\mathrm{div}\,K`$.
The [reference data](JabinWang/InviscidSobolev.lean) consist of a measurable
density, periodic initial data of mass one, a positive essential lower
bound *c*, and essential bounds *B*, *C* on the density and its first weak
partial derivatives on almost every spatial slice. Equation (2) is
[the distributional flux identity](JabinWang/IntegrableFlux.lean) with
smooth periodic tests of compact time support. The external field has
bounded weak divergence. Both diffusivities can vanish independently.

The proof obtains mass conservation from the equation, then
[selects a continuous representative](JabinWang/InviscidRepresentative.lean)
with spatial Lipschitz constant *dC*. The
[measurable spatial gradient](JabinWang/InviscidSelected.lean) is bounded
on every slice. The initial trace and almost every later slice agree
with the supplied density almost everywhere in space. This equality
also transfers the extended-valued relative entropy back to the raw law.

For the logarithmic test the [transport product rule](JabinWang/TransportProduct.lean)
yields a [weak heat balance](JabinWang/InviscidReferenceBalance.lean).
The [forward averages](JabinWang/InviscidHeatBalance.lean) have a continuous
time derivative. Taking the logarithm after averaging produces a
[weak chain rule](JabinWang/InviscidWeakLog.lean) with the squared score.
[TestingData.log_test](JabinWang/InviscidLogTest.lean) first removes the
smooth approximation and then shrinks the averaging interval on each
strict time prefix. This step requires convergence of the pairings.
Bounded velocities supply it directly. For the ordinary particle
equation, [theorem2_lipschitz_functions](JabinWang/Theorem2Lipschitz.lean)
allows integrable velocities with a spatial moment estimate.

[Corner.corner](Checks/CornerDensity.lean) proves that the normalized
distance profile on a circle coordinate is nondifferentiable at zero.
[Corner.comparison](Checks/CornerEquation.lean) proves its stationary
reference equation and applies the estimate to the heat particle laws
with $\sigma_N=1/N$ for every *N* > 0.

### Compact tests and essential kernel bounds

[theorem2_essential](JabinWang/Theorem2Essential.lean) is the entry
point for a smooth positive reference and the kernel assumptions of
Theorem 2. The [kernel data](JabinWang/EssentialKernel.lean) use
measurable periodic representatives and a weak divergence identity.
The size and oddness conditions hold almost everywhere. No value at
the origin is prescribed. The proof [selects representatives](JabinWang/KernelRepresentative.lean)
once and uses [absolute continuity of off-diagonal displacements](JabinWang/InviscidNull.lean)
to preserve the particle equations, the mean field and (8).
[estimate15_essential](JabinWang/Theorem2Essential.lean) gives the
corresponding bound on the absolute entropy and Fisher term.

[WeakSolution](JabinWang/InviscidEssential.lean) allows either ordinary
products or the [full Delort equation](JabinWang/DelortEquation.lean)
for odd velocities. Both use all joint tests. For a transposition
*S*<sub>*iℓ*</sub> and a spatial test derivative $b=\partial_{x_{i,j}}\phi$,
the latter integrates

```math
\frac12 K_j(x_i-x_\ell)\big(b(X)-b(S_{i\ell}X)\big).
```

* [OddVelocity.delort_top](JabinWang/DelortJoint.lean) proves the bound
  by controlling the [distance after a swap](JabinWang/DelortSwap.lean)
  on the torus, including across the cell faces.
* [function_iff_delort](JabinWang/DelortEquation.lean) proves agreement
  for [exchangeable densities](JabinWang/DelortExchange.lean) with
  absolutely integrable ordinary products. Restricting the Delort
  equation to invariant tests requires no separate exchangeability.
* [ParticleEquation.field](JabinWang/InviscidCurrent.lean) derives
  integrability of the external field along each coordinate on almost
  every prefix from the compact tests.
* The [exceptional vortex](Checks/DelortNull.lean) sets both velocity
  components and the divergence to one at the pole. The velocity
  fails pointwise oddness and the divergence has essential bound zero.
  The uniform particle law still satisfies the full comparison.

### Time comparison and the two viscosity regimes

[theorem2_joint](JabinWang/Theorem2Joint.lean) proves a finite-horizon
form of (16) for a **smooth positive reference** solving the expanded
equation (2) almost everywhere. The constant is chosen before *N*,
the particle diffusivity *τ* = *σ*<sub>*N*</sub>, the particle law and its
initial condition. It applies to both kernel classes and to all
*σ*, *τ* ≥ 0. The conclusion holds for the supplied law almost
everywhere in time and allows infinite initial relative entropy.

The [joint weak equation](JabinWang/InviscidJoint.lean) uses smooth
periodic permutation invariant tests with compact time support before
*T*. It integrates the sum of the ordered interactions as one function.
The [solution](JabinWang/InviscidEmpirical.lean) also satisfies (8) almost
everywhere, with a weak gradient required only for *τ* > 0.
[theorem2_functions](JabinWang/Theorem2Joint.lean) starts with
the ordinary function-kernel form of Definition 2.
Both statements take zero values for *K* and $`D=\mathrm{div}\,K`$
at the origin and use pointwise representatives of the kernel bounds.

Write $H_s=H_N(\rho_N\mid r^{\otimes N})(s)$, *R* = *A*+*L* for the two
kernel bounds below and *G* for a uniform bound on the Euclidean norm
of the score. The sharper [theorem2_smooth](JabinWang/Theorem2Smooth.lean)
uses the empirical consequences of the joint tests and yields

```math
H_s+\frac1N\le e^{C_d(B)Rs}
\left(H_0+\frac1N+\frac{(\sigma-\tau)^2}{4\tau}G^2s\right).
```

This holds for every *τ* > 0 and for *σ* = *τ* = 0 with zero error.
For equal diffusivities [theorem2_equal](JabinWang/Theorem2Smooth.lean)
uses just the moment constant *B*, with no separate score supremum.
For *σ* ≤ 2*τ* the quadratic coefficient is bounded by
$|\sigma-\tau|/4$. For 2*τ* < *σ* the
[coarse estimate](JabinWang/InviscidCoarse.lean) follows from
[(15)](JabinWang/InviscidEntropy.lean) and the two endpoint logarithms,
giving $`H_s\le H_0+2\|\log r\|_\infty+s(\|\mathrm{div}\,F\|_\infty+L)`$.
[EnergyPath.linear](JabinWang/InviscidHorizon.lean) combines the two
ranges, keeping the dependence on *T* explicit.

The proof [recovers time derivatives](JabinWang/InviscidCutoff.lean)
from compact tests, [completes a square](JabinWang/InviscidTests.lean)
in the particle score, and [identifies the logarithmic equation](JabinWang/InviscidReference.lean)
by reflection on the torus. The [smooth cutoff](JabinWang/InviscidSmoothLog.lean)
uses positivity only on the closed time interval.
[Admissible.limit](JabinWang/InviscidClosure.lean) also gives a
criterion for passing the test inequality to less regular data.

[TestingData.weak_of_current](JabinWang/InviscidWeakTest.lean) applies
that criterion to bounded, continuous, periodic tests with bounded
first weak derivatives. Their distributional heat operator may grow
linearly in the external velocity. At positive reference diffusivity,
[integration by parts on the particle marginals](JabinWang/InviscidParts.lean)
moves one derivative onto the particle density. This gives
[convergence of the integrated heat operator](JabinWang/InviscidHeatLimit.lean)
without a uniform Hessian bound. At zero reference diffusivity the
time derivative suffices. The [ordinary particle equation](JabinWang/InviscidPairCurrent.lean)
supplies absolute pair integrability on almost every prefix by testing
with sines and cosines. The version for antisymmetrized interactions,
`TestingData.weak_test`, keeps convergence of the full pair sum explicit.

* [VortexHeat.comparison_zero](Checks/InviscidVortex.lean) verifies the
  inviscid joint system at every particle count for an odd singular
  vortex, a uniform particle law and a nonconstant stationary reference.
* [VanishingHeat.linear_in_time](Checks/InviscidHeat.lean) gives
  $H_s\le Cs/N$ for the family below, with one constant for all
  particle counts and horizons. The [cancellation](JabinWang/InviscidFree.lean)
  removes the finite-particle correction when *K* = 0.

### The spatial estimate in Section 2.7

[PairBounds.spatial](JabinWang/DelortSpatial.lean) controls the sum of the
two interaction terms in (43) at each time. Write *r* for the reference
density, *s* for its score, and *D* for the distributional divergence of
*K*. The observable is

```math
V(x,z)= K(x-z)\cdot s(x)+D(x-z),\qquad
W(x,z)=V(x,z)-\int V(x,y)r(y)\,dy.
```

For a joint density *p* with finite entropy relative to $r^{\otimes N}$,
the estimate is

```math
\left|\frac{1}{N^2}\int p(X)\sum_{i,j} W(x_i,x_j)\,dX\right|
\le 48e^2((d+1)B+1)(A+L)\bigl(H_N+1/N\bigr).
```

It includes absolute integrability and a separate bound on the integral
of the absolute value of the sum. No permutation invariance of *p* is
needed. The sum includes the diagonal. Taking $K(0)=D(0)=0$ removes
self-interactions from the uncentered term and retains the full
mean-field subtraction.

* [VelocityBound.kernel](JabinWang/DelortKernel.lean) derives integrability
  from a component bound *A* or an inverse-distance bound *A* in dimension
  *d* > 1. In both cases *L* bounds $|D|$. The mean of *K* is unrestricted.
* [ScoreSlice.cancellation](JabinWang/DelortSlice.lean) requires *r* and
  its weak gradient *rs* to be bounded. It uses
  [translated integration by parts](JabinWang/DelortParts.lean) against
  the distributional divergence. The identity $`\int V(x,z)r(x)\,dx=0`$
  gives both cancellations for *W*.
* For (44), *B* bounds the integer $`L^p(r\,dx)`$ norms of the sum of the
  absolute values of the score components divided by *p*. For (45), *K*
  is odd and the same growth bound applies to a function *g* with
  $`|s_j(x)-s_j(z)|\le g(x)\,\mathrm{dist}(x,z)`$ for almost every *x*
  and all *z*, *j*. The distance is the maximum circle distance.
  [Symmetrization](JabinWang/PairSymmetry.lean) preserves the ordered sum.
  The [first moment](JabinWang/SymmetricPairEstimate.lean) controls the
  extra column mean after symmetrization. [Smooth positive
  references](JabinWang/SmoothScore.lean) satisfy both moment conditions.
* The [Delort pairing](JabinWang/DelortTesting.lean) controls an
  antisymmetrized test on a two-point law. It agrees with ordinary
  integration for exchangeable laws whenever the product is integrable.
  The [vortex check](Checks/DelortVortex.lean) uses a nonuniform stationary
  solution of (2) with nonzero induced velocity and both components of the
  localized vortex outside *L*<sup>2</sup>.

### Dependence on the time horizon in (16)

The preprint's display (16) has a factor $`1+\|K\|_\infty t`$ multiplying
the viscosity error. The proof after (43) has a term proportional to
$t|\sigma-\sigma_N|$ at *σ* = 0. The distinction matters if the
displayed constant must work for every time horizon.

[VanishingHeat.no_uniform_horizon](Checks/ViscosityTime.lean) rules out
that uniform interpretation even for smooth data with *F* = *K* = 0.
The limiting reference is $1+\cos(2\pi x_2)/2$ at every time.
The [particle solution](Checks/VanishingHeat.lean) is the product of
heat flows with the same initial density and diffusivity 1/*N*.
The normalized initial absolute entropy is finite and independent of
*N*, and the initial relative entropy is zero. At all times in
$[N,2N]$, the cosine observation gives a strictly positive lower bound
independent of *N*. For each fixed *M* the proposed upper bound
$(1+M)/N$ is eventually smaller, even if the comparison is required
only almost everywhere. This example concerns uniformity in the time
horizon. On a fixed interval [0, *T*], the viscosity term in (43) can
be bounded using *T*.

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

Let $X_1,\ldots,X_N$ be independent with common probability law *μ*.
Fix a particle *a* and set

```math
Z_a = \frac{1}{N}\left(\sum_{i=1}^N \psi(X_a,X_i)\right)^2.
```

For a jointly measurable kernel with $|\psi|\leq B$ everywhere and
$`\int\psi(z,y)\,d\mu(y)=0`$ for every *z*, the Lean theorem
[`interactionEnergy_exp_bound`](JabinWang/Theorem3.lean) proves integrability
and the uniform estimate

```math
\mathbb{E}\exp(Z_a) \leq \frac{1}{1-(eB)^2} \qquad (eB<1).
```

At $B<1/(2e)$, [`theorem3_pointwise`](JabinWang/Theorem3.lean) gives
4/3 as an upper bound for the exponential integral in (22). The result
works on any probability space. The argument uses a different count from (53)–(54).

1. [Expand the moment](JabinWang/Expansion.lean) of order *k* into words of
   length 2*k*. Each product has absolute value at most *B*<sup>2*k*</sup>.
2. [Integrate out a singleton](JabinWang/Cancellation.lean) using Fubini.
   Only the distinguished label *a* may occur exactly once.
3. [Count supports](JabinWang/Distinguished.lean). If *s* labels occur, then
   $2s\le 2k+1$, so *s* ≤ *k*. When *k* ≤ *N*, extend each support to a set of
   size *k*. This covers all surviving words by at most $\binom Nk k^{2k}$
   choices. For *k* > *N*, use the count *N*<sup>2*k*</sup> of all words.
4. [Normalize both counts](JabinWang/MomentBound.lean) to get
   $\mathbb E[Z_a^k]/k!\le ((eB)^2)^k$. [Integrate the exponential series](JabinWang/ExponentialMoment.lean)
   using this summable majorant.

### Exact uniform constants

The following refinements hold for every probability law and every *N* ≥ 1.

* For $|\varphi|\le1$ almost everywhere and $0\le b<1/2$,
  [Proposition 3 with variable exponent](JabinWang/SharpEmpirical.lean) bounds
  $\mathbb E\exp(bN(\mu_N\varphi-\mu\varphi)^2)$ by $1/\sqrt{1-2b}$.
* For 2*B*<sup>2</sup> < 1, [Theorem 3 with variable bound](JabinWang/SharpRow.lean)
  bounds (22) by $1/\sqrt{1-2B^2}$, with the almost-everywhere hypotheses
  below. Conditional on the distinguished sample, the diagonal term is a
  fixed shift *d*. [Averaging the two signs](JabinWang/ShiftedSquare.lean)
  bounds its contribution by $\cosh(td)\le\exp(t^2d^2/2)$. Hoeffding's
  bound handles the other *N*−1 terms. A [Gaussian integral](JabinWang/GaussianUpper.lean)
  converts the resulting estimate into a bound on the exponential square.

Both ranges and both constants are [optimal](JabinWang/OptimalSquares.lean)
for each fixed law admitting a measurable fair sign *φ*. Indeed, the
test *φ* and the row $\psi(x,y)=B\varphi(y)$ recover the sign
partition functions with parameters *b* and *B*<sup>2</sup>, respectively.
[The torus checks](Checks/OptimalSquares.lean) give the two equivalences
for Haar probability on the two-torus, including the optimal constant
$\sqrt2$ at *b* = 1/4 in Proposition 3.

### Almost-everywhere bounds and self-interaction

[`theorem3_eq22`](JabinWang/Theorem3AE.lean) recovers the constant in (22)
with the following hypotheses on a jointly measurable kernel. The same
hypotheses give the bound 4/3 in [`theorem3_ae`](JabinWang/Theorem3AE.lean).

- $0\le B<1/(2e)$.
- $|\psi(z,y)|\le B$ for $\mu\otimes\mu$-almost every pair.
- $|\psi(z,z)|\le B$ for *μ*-almost every *z*.
- The integral of $\psi(z,\cdot)$ against *μ* vanishes for *μ*-almost every *z*.

The [representative lemma](JabinWang/Representative.lean) constructs a bounded
centered kernel agreeing with the given kernel under both laws. The
[two-coordinate marginal](JabinWang/Coordinates.lean) transfers this agreement
to distinct particles. Self-interaction uses the diagonal bound separately.

For an atomless law on the real line, the kernel $\psi(z,y)=\mathbf{1}_{y=z}$
vanishes almost everywhere under the product law. Every row has mean zero.
For *N* = 1, however, *Z*<sub>1</sub> = 1 and the exponential integral is *e*, exceeding the
constant 2 obtained by substituting *B* = 0 in (22). [Checks.lean](Checks.lean)
verifies this example and explains why a choice of representative matters.

## Theorem 4 and Section 5

### Row suprema for Borel kernels

[**`theorem4_torus`**](JabinWang/Theorem4Density.lean) proves (24)–(25)
in half-open coordinates. Both means and the final integral use the given
density directly. Nonnegativity almost everywhere and mass one suffice.
The statement includes integrability of the exponential times the product
density. The [probability-law version](JabinWang/Theorem4Borel.lean) works
on any standard Borel space. It requires joint Borel measurability, the
two cancellations, the single inequality *γ* < 1 and *N* > 0.

* [The row envelope](JabinWang/BorelSupremum.lean) takes its supremum in
  [0, ∞]. A strict upper level set is the projection of a Borel
  set. [Universal measurability of analytic sets](JabinWang/AnalyticMeasure.lean)
  for finite measures follows by descending through Baire-space cylinders
  in measurable hulls. The proof uses countably many hull inclusions at
  each level. This supplies the measurable version needed for integration.
* [The extended rate](JabinWang/BorelRowRate.lean) controls the first
  absolute moment. The smallness inequality therefore ensures that almost
  every row is bounded over **all** second arguments. It also supplies
  the hypotheses for [Section 2.2](JabinWang/BorelPartition.lean), including
  uniqueness of the minimizer and the error estimate for the partition limit.
* [The exceptional-row test](Checks/Theorem4Borel.lean) permits an infinite
  supremum on one row and a nonzero diagonal. Conversely, in a
  [counterexample on the unit interval](Checks/RowFailure.lean), a kernel
  zero almost everywhere for the product law has partition function *e*<sup>2</sup>
  for every positive particle count. Taking Lean's default real supremum
  of an unbounded row would give a spurious upper bound of 2.

### Which values of a kernel matter

[**`theorem4_ae`**](JabinWang/Theorem4AE.lean) permits each cancellation
outside its own null set. It requires measurability up to null sets for
the product law and separately for $x\mapsto\varphi(x,x)$. It uses the
same constant as (25) with the smaller row size

```math
 G(x) = \max\left(\mathrm{ess}\,\sup_{z\sim\mu}
 |\varphi(x,z)|,\ |\varphi(x,x)|\right).
```

[The minimum theorem](JabinWang/SampledMinimum.lean) shows that a single
Borel representative realizes *G* as its pointwise row supremum almost
everywhere and is centered for **every** fixed argument. It minimizes all
the row moments at once. The proof [clips the entries](JabinWang/SampledClipping.lean)
to the measured size and discards the exceptional rows and columns.
[Theorem 3](JabinWang/Theorem3Completed.lean) and
[the estimates in Section 2.2 and Propositions 4–5](JabinWang/Theorem4SampledPartition.lean)
also allow the two completed sampling laws. The
[finite empirical table formula](JabinWang/EmpiricalEntries.lean) applies to
any function on a space with measurable singletons.

The [countable-column example](Checks/SampledRates.lean) has an infinite
pointwise supremum on almost every row and a finite, arbitrarily small
measured rate. A [second example](Checks/SampledAxes.lean) allows arbitrary
prescriptions on a row and a column. Both pointwise cancellations can fail
while both exponential estimates hold.

### Exponential bound

[`JabinWang.theorem4`](JabinWang/Theorem4.lean) proves (25) for independent
particles with any common probability law *μ*. Write

```math
g(x)=\sup_z|\varphi(x,z)|,\qquad
B=\sup_{q\ge1}\frac{\|g\|_{L^q(\mu)}}{q},\qquad
S_N=\frac1N\sum_{i,j=1}^N\varphi(X_i,X_j).
```

The kernel is jointly measurable and satisfies both identities in (24).
For every fixed second argument the first-variable mean is zero, and for
every fixed first argument the second-variable mean is zero. The Lean
statement makes the following conventions explicit.

- The supremum defining *g* is over **all** second arguments. For almost every
  *x*, the row is bounded, so this supremum also controls $\varphi(x,x)$.
  A product-almost-everywhere bound alone need not control the diagonal.
- The row supremum is almost everywhere strongly measurable. The supremum
  defining *B* ranges over real exponents and is finite. Lean checks finiteness
  in the extended nonnegative reals before converting the rate to a real number.

With the constant from page 45, for every *N* ≥ 1,

```math
\gamma=(1600^2+36e^4)B^2<1
\quad\Longrightarrow\quad
\mathbb E\left[\exp(S_N)\right]\le \frac{2}{1-\gamma}.
```

### Cancellation and counting

A term in the expansion of order *p* is indexed by two words *I*, *J* of length
*p*. For each particle *ℓ*, write *a*<sub>*ℓ*</sub> and *b*<sub>*ℓ*</sub> for its left and right
multiplicities. The pair is [compatible](JabinWang/PairIndex.lean) when
$a_\ell+b_\ell\ne 1$ for every label. A self-interaction uses the same label twice.

- [Lemma 10](JabinWang/DoubleCancellation.lean) uses the two identities in (55)
  to integrate out a particle that appears once. It works before any relabeling.
  Compatibility is necessary for a nonzero integral and does not guarantee it.
- [Lemma 11](JabinWang/RightWordEstimate.lean) counts right words for a fixed
  left word of length 2*k*. With *m* left singletons, there are at most
  $d=\lfloor(2k-m)/2\rfloor$ new labels. The [finite count](JabinWang/RightWords.lean)
  is at most $\binom{N}{d}(2k)^{2k}$. For 1 ≤ *k* and 2*k* ≤ *N* this gives
  $(4e)^k N^{k-m/2} k^{k+m/2}$.
- [Small examples](Checks/PairIndex.lean) test both cancellation directions,
  loops, reversed edges, zero-length words and exact counts.

For the moment bound, we [count both words together](JabinWang/WeightedPairs.lean).
Their union uses at most *p* labels since every used label occurs at least
twice among the 2*p* positions. Cover this union by a set of size
$r=\min(N,p)$. On each such set there are at most *r*<sup>*p*</sup> right words. The
[left signatures](JabinWang/SignatureCount.lean) number at most 4<sup>*p*</sup>, and
Lemma 8 bounds the total weight of each signature by *p*!. Consequently

```math
\sum_{(I,J)\,\mathrm{compatible}} \prod_\ell a_\ell!
\le \binom{N}{r} r^p p!\,4^p \le N^p p!\,(4e)^p .
```

### Definition 3 and the multiplicity in (60)

[Definition 3](JabinWang/ReducedWord.lean) puts the positive multiplicities
in increasing order followed by all the zeros. This determines the
[sorted vector](JabinWang/ReducedSignature.lean). A reduced word is
[unique in its orbit](JabinWang/ReducedUniqueness.lean) **if and only if**
the used labels have pairwise distinct multiplicities. In the range of
Proposition 5, already at *N* = 4 and *k* = 1, the words (1, 2) and (2, 1)
are [distinct reduced representatives of the same orbit](Checks/ReducedWord.lean).
We break ties by [first occurrence](JabinWang/CanonicalWord.lean).
This gives a unique representative for each orbit and preserves every
equality between positions in the word.

[Simultaneous relabeling](JabinWang/ReducedExpansion.lean) preserves
the integral. For a reduced left word *I*, the set $J_{m_I,n_I}$ in
[Lemmas 10 and 11](JabinWang/ReducedCancellation.lean) is exactly the set
of compatible right words. With $u=m_I+n_I$ used labels, the
[orbit size](JabinWang/ReducedOrbit.lean) is $N!/(N-u)!$, the number of
injections of those labels into the particle set. The
[regrouped expansion](JabinWang/OrbitExpansion.lean) sums once over
each canonical left word with this factor and over the entire right
block. For *N* = 4 and length two the two factors are 12 and 4.

### From the count to the exponential integral

[Expand the power](JabinWang/PairExpansion.lean) and remove the incompatible
pairs. For a fixed surviving pair, the [product-law estimate](JabinWang/PairEnvelope.lean)
in (62) bounds its absolute integral by the product of the moments of *g*
at the left multiplicities. The [one-particle bound](JabinWang/EnvelopeMoments.lean)
is $`\int g^n\,d\mu\le(eB)^n n!`$. Summing the resulting weights gives

```math
\frac{\mathbb{E}[S_N^p]}{p!}\le (4e^2 B)^p.
```

This one count covers both ranges in the paper. The Lean result
[`propositions4_5`](JabinWang/Theorem4.lean) recovers both stated constants.
The [even-moment argument](JabinWang/EvenExponential.lean) proves (56) by
integrating the series for $\cosh$ and using $\exp(t)\le2\cosh(t)$.

For applications, [`theorem4_of_envelope`](JabinWang/Theorem4.lean) allows
any nonnegative envelope satisfying the row bound and the integer moment
hypotheses. It proves exponential integrability and the same upper bound for
any $(4e^2 B)^2\le\gamma<1$. The [rank-one kernel test](Checks/Theorem4.lean)
applies this version with a constant envelope and two different centered factors.
