import JabinWang.Theorem1NegativeSobolev
import JabinWang.DriftEnvelope
import JabinWang.MaterialEstimate

/-!
# Theorem 1 with bounded external divergence

The external drift is specified by its weak divergence and integrability
in the weak tests. Including the drift in the material derivative allows
the entropy estimate to use only the bound on the divergence.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r a : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN E₀ D c M A : ℝ}

/-- The reference and joint representatives, the equation written with
the material derivative and the entropy estimate on the closed interval. -/
def Theorem1MaterialConclusion (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (P : ℝ → InteractionFields (Cell d) d) (R : ReferenceEquation (Cell d) E)
    (κ : KernelDistribution d) (t σ σN E₀ D c M A : ℝ) : Prop :=
  ∃ v Q q, SobolevReference r v P Q R t c M ∧
    SlabEquation v Q (materialEquation Q e R) e σ t ∧
    JointLimit ρ q t ∧ JointLiouvilleEquation q (configurationDrift ρ r P e w R) σN t ∧
    JointTraceContinuous q t ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
    LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (v s)) (Icc 0 t) ∧
    ∀ s ∈ Icc 0 t, Integrable (fun x => q s x * Real.log (q s x / productDensity N (v s) x))
      (Measure.pi fun _ => torusVolume d) ∧ particleEntropy (torusVolume d) (q s) (v s) ≤
        entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
          (16 * theorem1Constant d σ E₀ (divergenceCost σ σN D) c
            (sobolevGradientBound d M) ((d * d : ℕ) * A))
          (kernelNorm κ) σ σN s

/-- Theorem 1 from the two negative Sobolev hypotheses and a weak
external divergence. The constant is independent of the external velocity
and of the choice of a bound on the spatial Sobolev norms. -/
theorem theorem1_of_external_tests
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (he : Orthonormal ℝ e)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : ExternalField F f e D) (hspan : ∀ v : E, v = ∑ j, ⟪v, e j⟫ • e j)
    (hcell : ExternalTests (torusVolume d) id F e)
    (htest : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N,
      ExternalTests (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) (fun z => z.2 i) F e)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hi : LocallyIntegrable (r 0) volume) (ha : Measurable (Function.uncurry a))
    (htime : ReferenceTimeEquation r a t)
    (g : ℝ → Fin d → Cell d → ℝ) (H : ℝ → Fin (d * d) → Cell d → ℝ)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => H z.1 k z.2)) :
    let W := kernelMatrix hκ hκ'
    let U := kernelVector hκ hκ'
    let P := kernelFields W U g H
    let R := singularReference F f D W U r a P e
    SobolevSlab r P t c M → HessianSlope P t A →
    (∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
      a q x + ((∑ j, ⟪F x + ∑ i, kernelConvolution κ i (r q) x • e i, e j⟫ * g q j x) +
        r q x * (f x + kernelConvolution (kernelDiv κ) () (r q) x)) =
        σ * ∑ j, H q (finProdFinEquiv (j, j)) x) →
    SingularEntropySolution ρ r w e P R σN t →
    Theorem1MaterialConclusion ρ r w e P R κ t σ σN E₀ D c (referenceSize r P t A) A := by
  intro W U P R hr hH heq hsol
  have hk : KernelSplit κ W U (4 * kernelNorm κ) := kernelSplit_chosen hκ hκ'
  obtain ⟨hm, hr'⟩ := hr.intrinsic hM hH
  obtain ⟨Q, hq, hb⟩ := hr'.boundedFields hm hA hH
    (hk.bounds hr' (fun _ => rfl) (fun _ => rfl))
  have hpde : SlabEquation r Q (materialEquation Q e R) e σ t := by
    apply material_slab hr' hm hq hk he hF hD ha hg hh
    filter_upwards [hr.spatial, heq] with q hq' hqe
    filter_upwards [hqe] with x hx
    obtain ⟨hv, hd⟩ := hk.convolution_eq hq' e x
    rw [hv, hd] at hx
    exact hx
  obtain ⟨b, henv⟩ := hk.driftEnvelope (a := a) he hspan hF hr' hm
    hsol.measurable hsol.nonneg hsol.mass hcell htest
  have hd : StronglyMeasurable (Function.uncurry R.drift) :=
    hk.drift_measurable hF hr.measurable hg
  have hdt := henv.time_integrable ha hd he hq hm hpde
  obtain ⟨v, hv⟩ := hr'.withFields (R := R) ht hm hq htime ha hi hdt
  have heq' := material_slab_congr hpde hr.measurable hv.slab.measurable hv.agree
  have hs := (hsol.onTests he).changeReference hv.agree hq.vector hq.matrix
  have hf : Measurable (Function.uncurry R.divF) :=
    (measurable_const.max (measurable_const.min hF.div_measurable)).comp measurable_snd
  have hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D := fun _ _ => boundedDiv_bound f hD
  have hkernel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ v (densityScore ρ w) e Q (materialEquation Q e R) s
        (empiricalDivergence ρ (densityScore ρ w) e P s) := by
    filter_upwards [hsol.gradient, ae_restrict_mem measurableSet_Icc] with s hgrad hst
    obtain ⟨hu, hw⟩ := hgrad.score hsol.measurable hsol.nonneg
    exact hv.kernelActions_of_integrable ht hst hc he hdt (materialEquation Q e R).dt 0 hk
      (fun _ => rfl) (fun _ => rfl) (ae_of_all _ fun _ => rfl) hf hdiv
      hsol.measurable hsol.nonneg hsol.mass hu hw (fun _ => MemLp.zero')
  have hK := kernelNorm_nonneg κ
  have hA' : 0 ≤ ((d * d : ℕ) : ℝ) * A := by positivity
  obtain ⟨q, hl, hw, htq, hinit, hagree, hlsc, hu⟩ :=
    theorem1_material_slab hN ht hσ hσN (mul_nonneg (by norm_num) hK) hE hD hc hA' he
      hv.density h₀ hb hdiv hs hsol.joint hv.slab hv.equation heq' hkernel hd hdt ⟨b, henv⟩
  rw [particleEntropy_congr_reference (ρ 0) hv.initial] at hu
  refine ⟨v, Q, q, hv, heq', hl, hw, htq, hinit, hagree, hlsc, fun s hst => ⟨(hu s hst).1, ?_⟩⟩
  have hpos := particleEntropy_nonneg (hl.nonneg s) (hl.mass s hst)
    (fun x => hc.trans_le ((hv.density s hst).1 x)) (hv.density s hst).2 (hu s hst).1
  exact (hu s hst).2.trans (entropyUpperBound_rescale (theorem1Constant_nonneg hσ hE
    (divergenceCost_nonneg hD))
    hK hst.1 (hpos.trans (hu s hst).2))

end JabinWang
