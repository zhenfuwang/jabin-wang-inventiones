import JabinWang.PowerFields
import JabinWang.PowerEstimate
import JabinWang.Theorem1Flux

/-!
# A first-order entropy estimate from the two weak equations

The coefficient uses the essential first-order norm of the density.
The uniform higher norm enters only the construction of the tests.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c A : ℝ}

/-- The first-order norm is defined from the given density. -/
noncomputable def size (r : ℝ → Cell d → ℝ) (t : ℝ) : ℝ :=
  firstOrderSize r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t

/-- The common constant in the exponent and the diffusivity error.
The factor 16 absorbs the choice of bounded potentials. -/
noncomputable def coefficient (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (f : Cell d → ℝ) (t σ σN c : ℝ) : ℝ :=
  16 * constant d σ (normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ 0))
    (divergenceCost σ σN (divergenceSize f)) c (size r t)

/-- The right hand side in Theorem 1. -/
noncomputable def upper (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (t σ σN c : ℝ) : ℝ → ℝ :=
  entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
    (coefficient ρ r f t σ σN c) (kernelNorm κ) σ σN

/-- Almost everywhere for the given densities and everywhere for their
continuous representatives. The joint law is continuous against every
bounded measurable test by `JointLimit.continuous`. -/
def Estimate (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (t σ σN c : ℝ) : Prop :=
  let B := upper ρ r κ f t σ σN c
  (∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤ B s) ∧
  ∃ (v : ℝ → Cell d → ℝ) (q : ℝ → (Fin N → Cell d) → ℝ),
    ContinuousOn (Function.uncurry v) (Icc 0 t ×ˢ univ) ∧ JointLimit ρ q t ∧
    v 0 =ᵐ[volume] r 0 ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 t),
      v s =ᵐ[volume] r s ∧ q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
    LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (v s)) (Icc 0 t) ∧
    ∀ s ∈ Icc 0 t, (∀ x, c ≤ v s x) ∧ (∫ x, v s x ∂torusVolume d) = 1 ∧
      Integrable (fun x => q s x * Real.log (q s x / productDensity N (v s) x))
        (Measure.pi fun _ => torusVolume d) ∧
      particleEntropy (torusVolume d) (q s) (v s) ≤ B s

/-- The off-diagonal integrations by parts use the original joint
gradient together with the finite Fisher integral in (8). -/
theorem scored_slices (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherGradient ρ w e s)
    (hj : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ScoredLaw (particleSlice ρ s) (densityScore ρ w) e := by
  filter_upwards [jointScore_particleSlice hm hp hf hj, densityScore_particleSlice hm hp hf,
    ae_restrict_mem measurableSet_Icc] with s hs hu hst
  haveI := particleSlice_probability (hp s) (hmass s hst)
  exact scored_particleSlice hs fun i => (hu i).integrable (by norm_num)

set_option maxHeartbeats 600000 in
/-- From the distributional equations to a common reference and all
weak identities. The density and its first derivatives determine the
coefficient for each choice of the Fisher parameter. -/
theorem distributional_evolution
    (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReferenceData r t c) (heq : TorusFluxEquation κ F r e σ t)
    (hH : HessianPower (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t A)
    (hj : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    let W := kernelMatrix hκ hκ'
    let U := kernelVector hκ hκ'
    let P := kernelFields W U (canonicalGrad r) (canonicalHess r)
    let a := splitSource W U F f r P e σ
    let R := singularReference F f (divergenceSize f) W U r a P e
    DistributionalEntropySolution ρ r w e P R σN t →
    let u := densityScore ρ w
    let δ := empiricalDivergence ρ u e P
    let K := 4 * kernelNorm κ
    ∃ v Q, ReferenceSlab v Q R t ∧ v 0 =ᵐ[volume] r 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), v s =ᵐ[volume] r s) ∧
      (∀ s ∈ Icc 0 t, (∀ x, c ≤ v s x) ∧ (∫ x, v s x ∂torusVolume d) = 1) ∧
      (∀ s ∈ Icc 0 t, (Q s).FirstOrderBounds K (size r t)) ∧
      EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
        (particleDrift (torusVolume d) ρ v Q e u R (torusTests N e)) R.divF δ ∧
      MaterialEvolution ρ v u e Q R δ σ σN t ∧
      ∀ β : ℝ, 0 < β → ∀ᵐ s ∂volume.restrict (Icc 0 t),
        SpatialEstimate (torusVolume d) ρ v u e Q β K (cost d β (size r t / c)) s := by
  intro W U P a R hsol
  have hk : KernelSplit κ W U (4 * kernelNorm κ) := kernelSplit_chosen hκ hκ'
  have he := e.orthonormal
  have hspan (v : E) : v = ∑ j, ⟪v, e j⟫ • e j := by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm
  let D := divergenceSize f
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hfield := hF.distributional.externalField
  obtain ⟨M, hM, hs⟩ := hr.slab ht.le heq W U
  have hg := canonicalGrad_measurable hr.measurable
  have hh := canonicalHess_measurable hr.measurable
  have hi := integrable_of_integral_eq_one hr.initial
  have htime := ((torusFlux_iff_referenceTime ht.le hk hs he hF hr.periodic hi).mp heq).split
    ht.le hk hs
  have ha : Measurable (Function.uncurry a) :=
    hk.measurable_source hfield hr.measurable hg hh
  have htest := hsol.externalTests hk he hfield hs hM hg
  have hp := hk.bounds hs (fun _ => rfl) (fun _ => rfl)
  have hG : 0 ≤ size r t := firstOrderSize_nonneg _ _ _
  obtain ⟨Q, hq⟩ := representatives hs hM hg hG (hs.firstOrderSize_bound hM)
  have hdata := hq.toSobolevFields
  have hpde : SlabEquation r Q (materialEquation Q e R) e σ t :=
    JabinWang.material_slab hs hM hdata hk he hfield hD ha hg hh
      (ae_of_all _ fun _ => ae_of_all _ fun _ => sub_add_cancel _ _)
  obtain ⟨b, henv⟩ := hk.driftEnvelope (a := a) he hspan hfield hs hM
    hsol.measurable hsol.nonneg hsol.mass hF.distributional.tests htest
  have hd : StronglyMeasurable (Function.uncurry R.drift) :=
    hk.drift_measurable hfield hr.measurable hg
  have hdt := henv.time_integrable ha hd he hdata hM hpde
  obtain ⟨v, hv⟩ := hs.withFields (R := R) ht hM hdata htime ha
    (periodic_locallyIntegrable hr.periodic hi) hdt
  have heq' := material_slab_congr hpde hr.measurable hv.slab.measurable hv.agree
  have htests := (hsol.onTests he).changeReference hv.agree hq.vector hq.matrix
  have hf : Measurable (Function.uncurry R.divF) :=
    (measurable_const.max (measurable_const.min hfield.div_measurable)).comp measurable_snd
  have hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D := fun _ _ => boundedDiv_bound f hD
  have hkernel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ v (densityScore ρ w) e Q (materialEquation Q e R) s
        (empiricalDivergence ρ (densityScore ρ w) e P s) := by
    filter_upwards [hsol.gradient, ae_restrict_mem measurableSet_Icc] with s hgrad hst
    obtain ⟨hu, hw⟩ := hgrad.score hsol.measurable hsol.nonneg
    exact hv.kernelActions_of_integrable ht hst hc he hdt (materialEquation Q e R).dt 0 hk
      (fun _ => rfl) (fun _ => rfl) (ae_of_all _ fun _ => rfl) hf hdiv
      hsol.measurable hsol.nonneg hsol.mass hu hw (fun _ => MemLp.zero')
  have hscore := scored_slices hsol.measurable hsol.nonneg hsol.mass hsol.gradient hj
  have hK := kernelNorm_nonneg κ
  refine ⟨v, Q, hv.slab, hv.initial, hv.agree, hv.density, hq.bounds hp, htests, ?_⟩
  exact material_evolution hN ht hσN (mul_nonneg (by norm_num) hK) hD hc hG he
    hv.density (hq.bounds hp) (hq.pairMatrix hp hk (fun _ => rfl))
    (hq.spatial hs hv) (hq.power hH) hscore hdiv htests hv.slab hv.equation
    heq' hkernel hd hdt ⟨b, henv⟩

set_option maxHeartbeats 600000 in
/-- The flux equation and the centered particle equation imply the
estimate. All bounds on the selected fields are derived here. -/
theorem of_distributional
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReferenceData r t c) (heq : TorusFluxEquation κ F r e σ t)
    (hH : HessianPower (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t A)
    (hj : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    let W := kernelMatrix hκ hκ'
    let U := kernelVector hκ hκ'
    let P := kernelFields W U (canonicalGrad r) (canonicalHess r)
    let a := splitSource W U F f r P e σ
    let R := singularReference F f (divergenceSize f) W U r a P e
    DistributionalEntropySolution ρ r w e P R σN t →
    Estimate ρ r κ f t σ σN c := by
  intro W U P a R hsol
  obtain ⟨v, Q, hsv, hvi, hva, hvd, hbQ, htests, h, hred⟩ :=
    distributional_evolution hN ht (hσ.trans_le hσN) hc e hκ hκ' hF hr heq hH hj hsol
  have hK := kernelNorm_nonneg κ
  have hD : 0 ≤ divergenceSize f := ENNReal.toReal_nonneg
  have hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ divergenceSize f :=
    fun _ _ => boundedDiv_bound f hD
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hfin : FiniteEntropyDensity m (ρ 0) :=
    ⟨ae_of_all _ (hsol.nonneg 0), hsol.mass 0 (left_mem_Icc.mpr ht.le), hsol.initial⟩
  have hE := hfin.normalizedEntropy_nonneg N
  have h₀ : logPairing m (ρ 0) (ρ 0) ≤ N * normalizedEntropy N m (ρ 0) :=
    le_of_eq (mul_div_cancel₀ _ (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)).symm
  obtain ⟨q, hl, _, _, hinit, hagree, hlsc, hu⟩ :=
    h.estimate hN ht hσ hσN (mul_nonneg (by norm_num) hK) hE hD hc e.orthonormal
      hvd h₀ hbQ (hred σ hσ) hdiv htests hsol.joint hsv
  rw [particleEntropy_congr_reference (ρ 0) hvi] at hu
  have hb (s) (hst : s ∈ Icc 0 t) :
      particleEntropy (torusVolume d) (q s) (v s) ≤ upper ρ r κ f t σ σN c s := by
    have hpos := particleEntropy_nonneg (hl.nonneg s) (hl.mass s hst)
      (fun x => hc.trans_le ((hvd s hst).1 x)) (hvd s hst).2 (hu s hst).1
    exact (hu s hst).2.trans (entropyUpperBound_rescale (constant_nonneg hσ hE
      (divergenceCost_nonneg hD)) hK hst.1 (hpos.trans (hu s hst).2))
  refine ⟨?_, v, q, hsv.continuous, hl, hvi, hinit, hva.and hagree, hlsc,
    fun s hs => ⟨(hvd s hs).1, (hvd s hs).2, (hu s hs).1, hb s hs⟩⟩
  filter_upwards [hva, hagree, ae_restrict_mem measurableSet_Icc] with s hs hqs hst
  rw [← particleEntropy_congr_reference (ρ s) hs]
  refine le_trans (le_of_eq ?_) (hb s hst)
  unfold particleEntropy normalizedRelativeEntropy
  refine congrArg (· / (N : ℝ)) (integral_congr_ae ?_)
  filter_upwards [hqs] with x hx
  rw [hx]

end JabinWang.FirstOrder
