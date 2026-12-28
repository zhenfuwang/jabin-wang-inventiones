import JabinWang.FormIntegration
import JabinWang.PotentialCurrent
import JabinWang.FisherEndpoint
import JabinWang.DistributionGradient

/-!
# The quadratic current estimate for a weak particle gradient
-/

namespace JabinWang
open MeasureTheory Set Filter Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f k : Cell d → ℝ} {t C σ T : ℝ}
  {κ : KernelDistribution d}

theorem FisherGradient.torusScore (h : FisherGradient ρ w e t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hn : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (i : Fin N) :
    TorusScore (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)
      (fun z => z.2 i) (fun j z => ⟪densityScore ρ w i z,e j⟫) := by
  haveI := particleLaw_finite hm hp hn
  obtain ⟨hu,hw⟩ := h.score hm hp
  have hj (j) := (hu i).inner_const (𝕜 := ℝ) (e j)
  exact ⟨(measurable_pi_apply i).comp measurable_snd,
    fun hP => particleLaw_spatial_ae ρ t i (ae_restrict_of_ae hP),
    fun j => (hj j).integrable (by norm_num),fun j => (hj j).integrable_sq,hw.spatial i⟩

theorem DistributionGradient.torusScore (h : DistributionGradient ρ w e t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hn : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hf : FisherData ρ w t) (i : Fin N) :
    TorusScore (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)
      (fun z => z.2 i) (fun j z => ⟪densityScore ρ w i z,e j⟫) := by
  have hs := h.slices hm hp hn he ((ae_restrict_mem measurableSet_Icc).mono
    fun _ hs => hf.restrict hs.2)
  exact (hf.gradient (right_mem_Icc.mpr ht) hm hp hn he hs).torusScore hm hp hn i

theorem torusScore_cost (e : OrthonormalBasis (Fin d) ℝ E)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hn : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (ht : 0 ≤ t) (i : Fin N)
    (h : TorusScore (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)
      (fun z => z.2 i) (fun j z => ⟪densityScore ρ w i z,e j⟫)) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    scoreCost (particleLaw m ρ t) (fun j z => ⟪densityScore ρ w i z,e j⟫) =
      t + (∫ z, ‖densityScore ρ w i z‖ ^ 2 ∂particleLaw m ρ t) / 4 := by
  intro m
  have hs (z) : ∑ j, ⟪densityScore ρ w i z,e j⟫^2 = ‖densityScore ρ w i z‖^2 := by
    simpa only [real_inner_comm (densityScore ρ w i z),Real.norm_eq_abs,sq_abs] using
      e.sum_sq_norm_inner_right (densityScore ρ w i z)
  have he : (particleLaw m ρ t).real univ = t :=
    (congrArg ENNReal.toReal (particleLaw_mass hm hp hn)).trans (ENNReal.toReal_ofReal ht)
  rw [scoreCost,he,← Finset.sum_div,← integral_finset_sum _ (fun j _ => h.square j)]
  simp only [hs,m]

end JabinWang
