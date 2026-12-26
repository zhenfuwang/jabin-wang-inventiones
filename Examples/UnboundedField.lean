import JabinWang.Theorem1NegativeSobolev

/-!
# Theorem 1 with a possibly unbounded external velocity

A large velocity tangent to the level sets of the reference density
does not affect its material derivative. It suffices to control the scalar
product with the gradient together with square integrability against
the particle marginals. Neither bound appears in the entropy estimate.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r a : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN E₀ D c M A : ℝ}

private theorem measurable_mean_divergence {P : ℝ → InteractionFields (Cell d) d}
    {W U K} (hk : KernelSplit κ W U K)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2)) :
    Measurable (Function.uncurry (meanDivergence U P)) := by
  have hm : Measurable (fun z : (ℝ × Cell d) × Cell d => (z.1.1, z.1.2 - z.2)) := by fun_prop
  unfold Function.uncurry meanDivergence
  exact Finset.measurable_sum Finset.univ fun j _ =>
    (((hk.vector_meas j).comp measurable_snd).mul
      ((hg j).comp hm)).stronglyMeasurable.integral_prod_right'.measurable

/-- Only the component of the external drift paired with the reference
gradient needs an essential bound. -/
theorem theorem1_unboundedField
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (he : Orthonormal ℝ e)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : ExternalField F f e D) (hL : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ∀ i : Fin N, MemLp (fun z => F (z.2 i)) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hi : LocallyIntegrable (r 0) volume) (ha : Measurable (Function.uncurry a))
    (htime : ReferenceTimeEquation r a t)
    (g : ℝ → Fin d → Cell d → ℝ) (H : ℝ → Fin (d * d) → Cell d → ℝ)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => H z.1 k z.2))
    (hb : ∃ B : ℝ, ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
      |∑ j, ⟪F x, e j⟫ * g q j x| ≤ B) :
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
    Theorem1Conclusion ρ r w e P R κ t σ σN E₀ D c (referenceSize r P t A) A := by
  intro W U P R hr hH heq hsol
  have hk : KernelSplit κ W U (4 * kernelNorm κ) := kernelSplit_chosen hκ hκ'
  obtain ⟨hm, hr'⟩ := hr.intrinsic hM hH
  let S := singularReference (0 : Cell d → E) f D W U r a P e
  have hz : ∃ B : ℝ, ∀ᵐ x ∂(volume : Measure (Cell d)), ‖(0 : Cell d → E) x‖ ≤ B :=
    ⟨0, by simp⟩
  have hpde : SlicedEquation r P R e σ t := by
    refine ⟨ae_of_all _ fun _ => ae_of_all _ fun _ => rfl, ?_, ?_, ha,
      Finset.measurable_sum Finset.univ (fun j _ => hh (finProdFinEquiv (j, j))), ?_,
      measurable_mean_divergence (P := P) hk hg, ?_⟩
    · filter_upwards [hr.spatial, heq] with q hq hqe
      filter_upwards [hqe, hF.boundedDiv_eq] with x hx hf
      obtain ⟨hv, hd⟩ := hk.convolution_eq hq e x
      rw [hv, hd, ← hf] at hx
      exact hx
    · obtain ⟨C, hC⟩ := hk.bounded_transport he hr' hm (R := S) (F := 0) (D := D)
        (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl) hz
        (fun _ _ => boundedDiv_bound f hD)
      obtain ⟨B, hB⟩ := hb
      refine ⟨B + C, ?_⟩
      filter_upwards [hB, hC] with q hq hq'
      filter_upwards [hq, hq'] with x hx hx'
      have hid : referenceTransport r P R e q x =
          (∑ j, ⟪F x, e j⟫ * g q j x) + referenceTransport r P S e q x := by
        simp only [referenceTransport, R, S, singularReference, Pi.zero_apply, zero_add,
          inner_add_left, add_mul, Finset.sum_add_distrib, add_assoc]
        rfl
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add hx hx')
    · exact (measurable_const.max (measurable_const.min hF.div_measurable)).comp measurable_snd
    · intro j
      exact ((hk.drift_measurable (P := P) (a := a) hF hr.measurable hg).inner
        (stronglyMeasurable_const (b := e j))).measurable
  refine theorem1_kernel hN ht hσ hσN hE hD hc hm hA he hk (fun _ => rfl) (fun _ => rfl)
    hr' hi hH h₀ (fun _ _ => boundedDiv_bound f hD) hsol htime hpde (ae_of_all _ fun _ => rfl) ?_
  have hzero : ExternalField (0 : Cell d → E) 0 e 0 := by
    refine ⟨stronglyMeasurable_const, fun _ _ => rfl, measurable_const, by simp, ?_⟩
    intro φ _
    simp
  have hzdrift := hk.drift_measurable (P := P) (a := a) hzero hr.measurable hg
  have hsmeas : StronglyMeasurable (Function.uncurry S.drift) := hzdrift
  filter_upwards [ae_restrict_mem measurableSet_Icc, hL] with s hs hLs
  haveI : IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) :=
    particleLaw_finite hsol.measurable hsol.nonneg (fun q hq => hsol.mass q (Icc_subset_Icc_right hs.2 hq))
  intro i
  have hv := hk.lift_memLp he hr' hm (R := S) (F := 0) (ae_of_all _ fun _ => rfl) hz hsmeas ρ hs i
  have hid : R.lift i = (fun z => F (z.2 i)) + S.lift i := by
    funext z
    simp [ReferenceEquation.lift, R, S, singularReference]
  rw [hid]
  exact (hLs i).add hv

end JabinWang
