import JabinWang.VorticityEquation
import JabinWang.SmoothReferenceTime
import JabinWang.TimePathTest

/-!
# Affine changes of signed vorticity and the initial term in (4)
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Filter Set Inviscid
open scoped Topology ContDiff

noncomputable section

variable {r : ℝ → Cell 2 → ℝ} {T σ Γ c M s : ℝ} {φ : ℝ × Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A constant shift followed by a change of scale can turn signed
vorticity into a probability density. -/
def affine (a b : ℝ) (r : ℝ → Cell 2 → ℝ) (s : ℝ) (x : Cell 2) := a * r s x + b

theorem timePair_const (hT : 0 ≤ T) (hc : ContDiff ℝ ∞ φ) (ht : CompactTime T φ) :
    timePair (fun _ _ => 1) T φ = 0 := by
  have he := timePath_test (r := fun _ _ => 1) (g := fun _ _ => 0) hT
    (integrable_const _) (integrable_const _) (integrable_const _)
    (by simp) hc ht.terminal
  simpa only [timePair, zero_mul, integral_zero, intervalIntegral.integral_zero, neg_zero] using he

theorem timePair_affine (hT : 0 ≤ T) (hc : ContDiff ℝ ∞ φ) (hp : SpacePeriodic φ)
    (ht : CompactTime T φ) (hi : Integrable (r 0) (torusVolume 2))
    (hr : Integrable (Function.uncurry r) ((volume.restrict (Icc 0 T)).prod (torusVolume 2)))
    (a b : ℝ) : timePair (affine a b r) T φ = a * timePair r T φ := by
  let μ := (volume.restrict (Icc 0 T)).prod (torusVolume 2)
  let g := fun z : ℝ × Cell 2 => deriv (fun s => φ (s, z.2)) z.1
  have hg : Continuous g := continuous_time_deriv (r := Function.curry φ) hc
  have hg' : Integrable g μ := by
    have h := continuous_cell_time_integrable hg hT
    rwa [uIoc_of_le hT, restrict_Ioc_eq_restrict_Icc] at h
  have hd : Integrable (fun z => r z.1 z.2 * g z) μ := by
    obtain ⟨C, hC⟩ := continuous_cell_bound hg T
    have ha : ∀ᵐ z ∂μ, ‖g z‖ ≤ C :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_le hg.norm.measurable measurable_const)).mpr hC
    simpa only [Function.uncurry_def, mul_comm] using hr.bdd_mul' hg.aestronglyMeasurable ha
  have hsum : Integrable (fun z => affine a b r z.1 z.2 * g z) μ := by
    simpa only [affine, add_mul, mul_assoc] using (hd.const_mul a).add (hg'.const_mul b)
  have hp₀ := slice_test hc hp 0
  have ht₀ := timePair_const hT hc ht
  have ht₁ : (∫ z, g z ∂μ) + (∫ x, φ (0,x) ∂torusVolume 2) = 0 := by
    rw [integral_prod _ hg']
    simpa only [timePair, intervalIntegral.integral_of_le hT,
      restrict_Ioc_eq_restrict_Icc, one_mul, g, μ] using ht₀
  have he : (∫ z, affine a b r z.1 z.2 * g z ∂μ) =
      a * (∫ z, r z.1 z.2 * g z ∂μ) + b * (∫ z, g z ∂μ) := by
    simp only [affine, add_mul, mul_assoc]
    rw [integral_add (hd.const_mul a) (hg'.const_mul b), integral_const_mul, integral_const_mul]
  have he₀ : (∫ x, affine a b r 0 x * φ (0,x) ∂torusVolume 2) =
      a * (∫ x, r 0 x * φ (0,x) ∂torusVolume 2) + b * (∫ x, φ (0,x) ∂torusVolume 2) := by
    simp only [affine, add_mul, mul_assoc]
    rw [integral_add ((hp₀.integrable_mul_right hi).const_mul a) (hp₀.integrable.const_mul b),
      integral_const_mul, integral_const_mul]
  simp only [timePair, intervalIntegral.integral_of_le hT, restrict_Ioc_eq_restrict_Icc]
  rw [integral_prod _ hsum, integral_prod _ hd] at he
  dsimp only [g, μ] at he ht₁
  rw [he, he₀]
  linear_combination b * ht₁

end

end SquareGreen

end JabinWang
