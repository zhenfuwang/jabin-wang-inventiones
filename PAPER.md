# A guide to the numbered results

The numbering follows [Jabin and Wang, arXiv:1706.09564v3](https://arxiv.org/abs/1706.09564v3).
The article appeared in [Inventiones Mathematicae 214, 523–591](https://doi.org/10.1007/s00222-018-0808-y).
The links lead to the source files of the Lean declarations. Names are relative to the
`JabinWang` namespace.

## The main estimate

Start with [`theorem1_original`](JabinWang/Theorem1Original.lean).
It bounds the extended relative entropy per particle. In the notation
of the paper, the proved inequality is

$$
 H_N(s)+\frac{1}{N}
 \le e^{M(K+K^2)s}\left(
 H_N(0)+\frac{1}{N}+
 M\big(1+s(1+K^2)\big)|\sigma-\sigma_N|\right).
$$

Here $K$ is the sum of the two infimum norms in Definition 1. The
[coefficient](JabinWang/FirstOrderPolynomial.lean) uses an arbitrary
positive diffusion floor $\beta\le\sigma_N$. The external field enters
through its divergence. No additional bound on $F$ is used.
For weak equations the regular current must be defined on the test
functions. See [the precise convention](README.md#scope-of-the-weak-formulations).

* **Times.** The estimate holds almost everywhere for the given
  densities. [`theorem1_original_traces`](JabinWang/Theorem1Original.lean)
  gives one choice of versions for every time and every diffusion floor.
  [`theorem1_original_continuous`](JabinWang/Theorem1Original.lean)
  treats prescribed continuous traces.
  [`theorem1_sobolev_closed`](JabinWang/Theorem1SobolevTimes.lean) retains
  every spatial Sobolev bound of the reference at every time, including
  both endpoints. [The reference statement](JabinWang/ReferenceSobolevClosed.lean)
  is independent of the particle equation.
  [`theorem1_classical`](JabinWang/Theorem1Classical.lean) realizes
  the essential gradient bound by an ordinary spatial derivative
  at a point of the closed time interval and the closed unit cell.
* **Dissipation.** For finite initial entropy,
  [`theorem1_split_w1`](JabinWang/Theorem1SplitW1.lean) keeps the defect
  in (8) divided by $N$ and half the relative Fisher dissipation on the
  left. It applies to a positive spatially Lipschitz reference.
* **Proof in Section 2.6.** [Equation (41)](JabinWang/Equation41.lean)
  uses Lemmas 3 and 4 on the two parts of the kernel.
  [Equation (42)](JabinWang/Equation42.lean) and
  [`theorem1_split_kl`](JabinWang/Theorem1SplitKL.lean) finish this
  argument when the Hessian moment rate displayed after Theorem 1 is
  finite. The [transposed estimate](JabinWang/FirstOrderInteraction.lean)
  proves the result without that rate. It uses the same signed interaction.

## Definitions

| Paper | Lean declaration | Interpretation |
| --- | --- | --- |
| Definition 1 | [`NegSobolev`](JabinWang/NegativeSobolev.lean), [`FrobeniusSize`](JabinWang/FrobeniusSize.lean), [`NegSobolev.frobenius_attained`](JabinWang/FrobeniusAttained.lean) | A periodic distribution acts by the negative pairing of a bounded potential with a test gradient. The infimum with the Euclidean or Frobenius norm is attained. |
| Definition 2 | [`EntropySolution`](JabinWang/CompactEntropy.lean), [`CompactFluxEquation`](JabinWang/CompactFlux.lean) | The first is the particle equation (6) with almost-everywhere dissipation (8). The second is the separate reference equation (2). The singular interactions use off-diagonal regularized actions. |
| Definition 3 | [`Reduced`](JabinWang/ReducedWord.lean), [`existsUnique_canonical`](JabinWang/CanonicalWord.lean) | The multiplicity ordering can have ties. First occurrence breaks ties when a unique representative is needed. |

## Theorems and corollary

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1 | [`theorem1_original`](JabinWang/Theorem1Original.lean), [`theorem1_compact`](JabinWang/Theorem1Compact.lean) | Relative entropy under the two compact weak equations, a positive diffusion floor, a positive reference and the two negative Sobolev conditions. |
| Corollary 1 | [`corollary1` and `corollary1_rate`](JabinWang/Corollary1.lean) | Entropy convergence for $\sigma_N\to\sigma$. Exchangeability gives fixed-label marginal convergence and the rate (13) when both input errors are $O(1/N)$. |
| Theorem 2 | [`theorem2`](JabinWang/Theorem2.lean), [`theorem2_closed`](JabinWang/Theorem2Closed.lean) | Equation (16) on a fixed interval. The two classes are bounded velocities and odd velocities controlled after multiplication by distance. The finite logarithmic norms and the role of $T$ are explained below. |
| Theorem 3 | [`theorem3_eq22`](JabinWang/Theorem3AE.lean) | The exponential estimate (22) distinguishes the product-law bound from the diagonal bound. |
| Theorem 4 | [`theorem4_torus`](JabinWang/Theorem4Density.lean), [`theorem4_borel`](JabinWang/Theorem4Borel.lean) | Both cancellations in (24) and the extended smallness condition give (25). For Borel kernels the [row measurability](JabinWang/BorelSupremum.lean) is proved. |

## Propositions

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Proposition 1 | [`proposition1`](JabinWang/Proposition1.lean) | Existence with finite initial entropy. Equation (9) holds for the selected times. Equation (10) holds on average, and for individual pairs under exchangeability. |
| Proposition 2 | [`proposition2`](JabinWang/Proposition2.lean) | In $d>1$ a zero-mean weak $L^d$ kernel admits a bounded divergence potential. |
| Proposition 3 | [`proposition3`](JabinWang/Proposition3.lean) | The empirical exponential bound holds with $C_1=4$ and $C_2=\sqrt{2}$ for observables bounded by one under the sampling law. |
| Proposition 4 | [`propositions4_5`](JabinWang/Theorem4.lean) | The first conjunct gives the normalized even-moment estimate for $4k>N$. |
| Proposition 5 | [`propositions4_5`](JabinWang/Theorem4.lean) | The second conjunct gives the estimate for $4\le4k\le N$. The proof bounds both moments for all orders. |

## Lemmas

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Lemma 1 | [`entropy_inequality`](JabinWang/Entropy.lean), [`entropy_inequality_densities_of_memLp`](JabinWang/EntropyDensities.lean) | Relative entropy and an exponential moment control a tilted expectation. |
| Lemma 2 | [`lemma2`](JabinWang/Lemma2.lean), [`lemma2_closed`](JabinWang/Lemma2Closed.lean) | The signed velocity and divergence actions enter with a viscosity error. The closed form retains the dissipation defect. |
| Lemma 3 | [`lemma3_sobolev`](JabinWang/Lemma3Sobolev.lean), [`lemma3_norm`](JabinWang/InteractionNorms.lean) | A negative Sobolev kernel with bounded divergence costs a quarter of the relative Fisher term and a multiple of $H_N+1/N$. |
| Lemma 4 | [`lemma4_sobolev`](JabinWang/Lemma4Sobolev.lean), [`lemma4_norm`](JabinWang/InteractionNorms.lean) | A bounded kernel with distributional divergence satisfies the complementary quarter-dissipation estimate. |
| Lemma 5 | [`lemma5`](JabinWang/Lemma5Real.lean) | The one-sided maximal-function estimate holds for the continuous Sobolev representative for every real $q>d$. The [constant must depend on the exponent](JabinWang/Lemma5Sharp.lean). |
| Lemma 6 | [`choose_le_exp_div`](JabinWang/Exponential.lean) | The exponential-series bound for a binomial coefficient. |
| Lemma 7 | [`card_positiveTuple`](JabinWang/Compositions.lean) | The number of ordered compositions with positive parts. |
| Lemma 8 | [`card_multiplicity_eq_factorial` and `sum_multinomial`](JabinWang/Multinomial.lean) | Count words of a prescribed multiplicity and sum over all signatures. |
| Lemma 9 | [`card_effective_le_sum`](JabinWang/Counting.lean), [`card_effective_le_exp`](JabinWang/EffectiveBound.lean) | Bound words with no singleton labels, including odd word lengths. |
| Lemma 10 | [`lemma10`](JabinWang/ReducedCancellation.lean) | A right word outside the compatible block contributes zero by the two cancellations. |
| Lemma 11 | [`lemma11`](JabinWang/ReducedCancellation.lean) | Count the right block for a fixed reduced left word. [The orbit expansion](JabinWang/OrbitExpansion.lean) includes the multiplicities of all relabelings. |

## Reading the qualifications

1. **Finite entropy and labels.** The negative sign in the initial
   entropy hypothesis of Proposition 1 would exclude every probability
   density on the unit-volume torus. The construction uses finite
   entropy. A [fixed-label counterexample](Checks/LabelCounterexample.lean)
   explains why (10) requires symmetry or averaging. The
   [persistent pair](Checks/LabelPersistence.lean) also distinguishes
   convergence of entropy per particle from convergence of a designated
   marginal.
2. **Size of the constants.** An estimate with a finite coefficient
   must account for the norms displayed in it. Theorem 1 has the
   first-order proof above. For Theorem 2 see the
   [logarithmic assumptions](README.md#weak-sobolev-data-for-both-classes-of-kernels),
   the [vanishing-density example](Checks/WeightedVortex.lean) and
   the [viscosity example](Checks/ViscosityTime.lean) excluding a
   horizon-independent mismatch bound in that generality. For Lemma 5,
   [`Morrey.OneSided.lower`](JabinWang/MorreyConstantLower.lean) proves
   that any admissible constant in dimension two satisfies
   $(q-2)^{-1} < 3+10^6 C_q^2$. The application fixes $q=d+1$.
3. **Values on null sets.** The diagonal in Theorems 3 and 4 is
   sampled even for nonatomic laws. Product-almost-everywhere bounds
   alone do not specify its values. [An example on the unit interval](Checks/RowFailure.lean)
   explains the extended supremum in Theorem 4. The [completed-law version of Theorem 3](JabinWang/Theorem3Completed.lean)
   and [`theorem4_ae`](JabinWang/Theorem4AE.lean) allow exceptions for the two
   sampling laws separately. [A single representative](JabinWang/SampledMinimum.lean)
   minimizes the row moments. Lemma 5 likewise uses a chosen
   representative when evaluating a Sobolev function at every point.
4. **Tied multiplicities.** [Two distinct reduced words](Checks/ReducedWord.lean)
   can describe the same orbit. [The expansion in reduced words](JabinWang/ReducedExpansion.lean)
   and the canonical version count all terms in (60).

## Remarks and scope

The [test of Remarks 1 and 2](Checks/Remark1.lean) gives smooth positive
initial data and a divergence-free shear for which the regularity
cannot propagate even locally. The [necessary conditions](JabinWang/ShearSpeedEstimate.lean)
apply to arbitrary interactions satisfying both negative Sobolev hypotheses.
The [exponential moment](JabinWang/ShearCurvatureTest.lean) is necessary
when the displayed Hessian rate is finite.
At zero interaction and positive diffusivity the same initial data
[admit an entropy solution](Checks/Remark1Weak.lean), and every such
solution loses second-order regularity on every positive prefix.
The matched-viscosity estimate in Remark 2 is covered by [`theorem1_split_matched`](JabinWang/Theorem1SplitW1KL.lean).
For Remarks 4–6 see [sharp marginal rates](Checks/SharpChaos.lean),
[Wasserstein estimates](JabinWang/TransportRate.lean) and
[the equal-viscosity comparison](JabinWang/Remark6.lean).
For Remark 7, [the moment estimates](JabinWang/Theorem2Moments.lean)
apply on the torus even for unequal viscosities.
[`momentReference_iff_flux`](JabinWang/TorusReferenceMomentsIff.lean)
compares these reference assumptions with the regularity and the
finite Hessian rate in Theorem 1. The [vortex example](Checks/VortexCurvature.lean)
uses both proofs of Theorem 1 for the same densities.
The PDE results take the indicated reference regularity as input.
The proposed domain extensions in Remarks 3 and 7 are separate
questions. This guide
indexes the numbered mathematical results on the torus. It does not
claim a line-by-line formalization of the discussion or the cited literature.

## Verification

Run `lake build` and `lake test` in the repository root.
[Checks.lean](Checks.lean) audits the dependencies of declarations in the
library and checks. The allowed axioms are `propext`, `Classical.choice`
and `Quot.sound`. Individual example commands appear in the
[build instructions](README.md#build).
