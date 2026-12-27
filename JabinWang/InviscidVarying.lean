import JabinWang.InviscidIntegralLimit
import JabinWang.ActionConvergence

/-!
# Integral convergence under a varying majorant

The observable converges almost everywhere. A sequence of majorants
converging in L¹ suffices, even if it has no common integrable bound.
The argument clips the absolute error and controls the discarded part
by the L¹ error of the majorants.
-/

namespace JabinWang.Inviscid
open MeasureTheory Filter
open scoped Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {u v : ℕ → X → ℝ} {a b : X → ℝ} {D : ℝ}

theorem pullback_approximation {π : X → Y} (hp : Measurable π)
    {V : ℕ → Y → ℝ} {B : Y → ℝ} (h : LpApproximation (μ.map π) 1 V B) :
    LpApproximation μ 1 (fun n => V n ∘ π) (B ∘ π) := by
  have hm : MeasurePreserving π μ (μ.map π) := ⟨hp,rfl⟩
  refine ⟨fun n => (h.terms n).comp_measurePreserving hm, h.limit.comp_measurePreserving hm, ?_⟩
  exact h.converges.congr' (Eventually.of_forall fun n =>
    (eLpNorm_comp_measurePreserving ((h.terms n).sub h.limit).aestronglyMeasurable hm).symm)

theorem IntegralLimit.varying (h : LpApproximation μ 1 v b) (hD : 0 ≤ D)
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hs : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ D * ‖v n x‖)
    (ha : ∀ᵐ x ∂μ, ‖a x‖ ≤ D * ‖b x‖)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (a x))) :
    IntegralLimit μ u a := by
  have hv (n) := memLp_one_iff_integrable.mp (h.terms n)
  have hb := memLp_one_iff_integrable.mp h.limit
  have hi (n) := ((hv n).norm.const_mul D).mono' (hu n) (hs n)
  have hj := (hb.norm.const_mul D).mono' (aestronglyMeasurable_of_tendsto_ae _ hu ht) ha
  let g := fun n x => min ‖u n x - a x‖ (D * ‖b x‖ + ‖a x‖)
  have hn : ∀ n x, 0 ≤ g n x := fun n x =>
    le_min (norm_nonneg _) (add_nonneg (mul_nonneg hD (norm_nonneg _)) (norm_nonneg _))
  have hg (n) : Integrable (g n) μ := by
    refine ((hi n).sub hj).norm.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (((hi n).sub hj).norm.aestronglyMeasurable.aemeasurable.min
        ((hb.norm.const_mul D).add hj.norm).aemeasurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hn n x)]
      exact min_le_left _ _
  have hl : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 0) := by
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0) := by
      filter_upwards [ht] with x hx
      refine squeeze_zero (fun n => hn n x) (fun n => min_le_left _ _) ?_
      simpa only [sub_self, norm_zero] using (hx.sub_const (a x)).norm
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x => D * ‖b x‖ + ‖a x‖) (fun n => (hg n).aestronglyMeasurable)
      ((hb.norm.const_mul D).add hj.norm) (fun n => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hn n x)]
        exact min_le_right _ _) hlim
  have ht' := hl.add (h.integral_norm_sub.const_mul D)
  rw [mul_zero, add_zero] at ht'
  refine ⟨hi, hj, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht'
  have he : Integrable (fun x => D * ‖v n x - b x‖) μ := ((hv n).sub hb).norm.const_mul D
  rw [← integral_sub (hi n) hj, ← integral_const_mul, ← integral_add (hg n) he]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((hi n).sub hj).norm ((hg n).add he) ?_)
  filter_upwards [hs n] with x hx
  dsimp only [g]
  rcases le_total ‖u n x - a x‖ (D * ‖b x‖ + ‖a x‖) with hle|hle
  · rw [min_eq_left hle]
    exact le_add_of_nonneg_right (mul_nonneg hD (norm_nonneg _))
  rw [min_eq_right hle]
  have hh := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (v n x) (b x)) hD
  linarith [norm_sub_le (u n x) (a x)]

end JabinWang.Inviscid
