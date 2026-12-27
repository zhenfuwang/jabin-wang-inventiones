import JabinWang.ClosedProduction

/-!
# The joint score and the Laplacian on each time prefix
-/

namespace JabinWang

open MeasureTheory Set Finset InteractionFields
open scoped RealInnerProductSpace ENNReal ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B T s σ : ℝ} {U : (Fin N → Cell d) → ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

/-- Integrate the distributional score identity up to a fixed endpoint.
The slices at zero and at the endpoint need no spatial derivative. -/
theorem ParticleTestingData.jointScore (h : ParticleTestingData ρ w e F T)
    (he : Orthonormal ℝ e) (hs : s ∈ Icc 0 T) (hf : FisherData ρ w s) :
    JointScore (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) (densityScore ρ w) e := by
  let m := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
  haveI : IsFiniteMeasure m := particleLaw_finite h.measurable h.nonneg
    (fun q hq => h.mass q (Icc_subset_Icc_right hs.2 hq))
  have hu := (h.coordinates he hs hf).1
  have hj := jointScore_particleSlice h.measurable h.nonneg
    (fisherGradient_of_joint h.measurable h.nonneg h.mass he h.fisher h.gradient) h.gradient
  intro i j φ hφ
  have hi : Integrable (fun z => jointPartial i j φ z.2) m :=
    (joint_memLp_top (partial_joint hφ i j)).integrable le_top
  have hk : Integrable (fun z => ⟪densityScore ρ w i z, e j⟫ * φ z.2) m :=
    (((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)).mul_of_top_left
      (joint_memLp_top hφ)
  change (∫ z, jointPartial i j φ z.2 ∂m) = _
  rw [integral_particleLaw_slices h.measurable h.nonneg hi,
    integral_particleLaw_slices h.measurable h.nonneg hk, ← integral_neg]
  have hsub : Ioc 0 s ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hj] with q hq
  exact hq i j φ hφ

/-- At a smooth potential the integrated Laplacian is the negative
pairing of the distributional score with the full gradient. -/
theorem JointScore.laplacian [IsFiniteMeasure μ] (h : JointScore μ w e)
    (hw : ∀ i, MemLp (w i) 2 μ) (hU : JointPeriodicTest U) :
    (∫ z, jointLaplacian U z.2 ∂μ) = -scoreCross μ w (configurationTest e U).grad := by
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun z => jointPartial i j (jointPartial i j U) z.2) μ :=
    (joint_memLp_top (partial_joint (partial_joint hU i j) i j)).integrable le_top
  have hj (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun z => ⟪w i z, e j⟫ * jointPartial i j U z.2) μ :=
    (((hw i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)).mul_of_top_left
      (joint_memLp_top (partial_joint hU i j))
  change (∫ z, ∑ i, ∑ j, jointPartial i j (jointPartial i j U) z.2 ∂μ) = _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (hi i)), scoreCross,
    ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (hi i)]
  simp only [configurationTest, inner_sum, real_inner_smul_right]
  simp_rw [mul_comm (fderiv ℝ U _ _)]
  erw [integral_finset_sum _ (hj i), ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => h i j _ (partial_joint hU i j)

end JabinWang
