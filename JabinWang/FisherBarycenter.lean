import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.LinearCombination

/-!
# Relative Fisher information under averaging

The score of an averaged density is the weighted average of the scores.
The exact loss is a conditional variance. We work with the density and
its unweighted gradient so that the vacuum convention is explicit.
-/

namespace JabinWang
open MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Relative Fisher integrand for a density, its weak derivative and a reference score. -/
noncomputable def fisherCost (r : ℝ) (u b : E) : ℝ := r * ‖r⁻¹ • u - b‖ ^ 2

theorem fisherCost_nonneg {r : ℝ} (hr : 0 ≤ r) (u b : E) : 0 ≤ fisherCost r u b :=
  mul_nonneg hr (sq_nonneg _)

theorem fisherCost_zero (r : ℝ) (u : E) : fisherCost r u 0 = ‖u‖ ^ 2 / r := by
  rw [fisherCost, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hr : r = 0
  · simp [hr]
  · field_simp

/-- Changing the center of the square adds an affine function of the two inputs. -/
theorem fisherCost_center {r : ℝ} {u : E} (hv : r = 0 → u = 0) (b c : E) :
    fisherCost r u b = (2 * ⟪c, u⟫ - r * (2 * ⟪c, b⟫ + ‖c‖ ^ 2)) +
      fisherCost r u (b + c) := by
  by_cases hr : r = 0
  · simp [hv hr, hr, fisherCost]
  unfold fisherCost
  rw [← sub_sub, norm_sub_sq_real (r⁻¹ • u - b) c, real_inner_comm c (r⁻¹ • u - b),
    inner_sub_right, real_inner_smul_right]
  field_simp
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {u : X → E}

/-- Integrability and the vacuum convention along a fiber. -/
structure DensityGradientData (μ : Measure X) (f : X → ℝ) (u : X → E) : Prop where
  nonneg : ∀ᵐ x ∂μ, 0 ≤ f x
  density : Integrable f μ
  gradient : Integrable u μ
  vacuum : ∀ᵐ x ∂μ, f x = 0 → u x = 0

theorem DensityGradientData.vacuum_average (h : DensityGradientData μ f u)
    (he : ∫ x, f x ∂μ = 0) : (∫ x, u x ∂μ) = 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg_ae h.nonneg h.density).mp he
  have hu : u =ᵐ[μ] 0 := by
    filter_upwards [hz, h.vacuum] with x hx hv using hv hx
  rw [integral_congr_ae hu]
  simp

variable [CompleteSpace E] {b : E}

theorem DensityGradientData.center (h : DensityGradientData μ f u)
    (hi : Integrable (fun x => fisherCost (f x) (u x) b) μ) (c : E) :
    Integrable (fun x => fisherCost (f x) (u x) (b + c)) μ ∧
    (∫ x, fisherCost (f x) (u x) b ∂μ) =
      (2 * ⟪c, ∫ x, u x ∂μ⟫ - (∫ x, f x ∂μ) * (2 * ⟪c, b⟫ + ‖c‖ ^ 2)) +
        ∫ x, fisherCost (f x) (u x) (b + c) ∂μ := by
  have ha := (h.gradient.const_inner (𝕜 := ℝ) c).const_mul (2 : ℝ)
  have hb := h.density.mul_const (2 * ⟪c, b⟫ + ‖c‖ ^ 2)
  have hj : Integrable (fun x => fisherCost (f x) (u x) (b + c)) μ := by
    refine (hi.sub (ha.sub hb)).congr ?_
    filter_upwards [h.vacuum] with x hx
    simp only [Pi.sub_apply, fisherCost_center hx b c, add_sub_cancel_left]
  refine ⟨hj, ?_⟩
  rw [← integral_inner h.gradient, ← integral_const_mul, ← integral_mul_const,
    ← integral_sub ha hb, ← integral_add (show Integrable (fun x => 2 * ⟪c, u x⟫ - f x * (2 * ⟪c, b⟫ + ‖c‖ ^ 2)) μ from ha.sub hb) hj]
  exact integral_congr_ae (h.vacuum.mono fun _ hx => fisherCost_center hx b c)

theorem DensityGradientData.variance (h : DensityGradientData μ f u)
    (hi : Integrable (fun x => fisherCost (f x) (u x) b) μ) :
    let R := ∫ x, f x ∂μ
    let U := ∫ x, u x ∂μ
    (∫ x, fisherCost (f x) (u x) b ∂μ) =
      fisherCost R U b + ∫ x, fisherCost (f x) (u x) (R⁻¹ • U) ∂μ := by
  intro R U
  have he := (h.center hi (R⁻¹ • U - b)).2
  have ha := fisherCost_center h.vacuum_average b (R⁻¹ • U - b)
  change fisherCost R U b = _ + fisherCost R U (b + (R⁻¹ • U - b)) at ha
  rw [add_sub_cancel, show fisherCost R U (R⁻¹ • U) = 0 by simp [fisherCost], add_zero] at ha
  rw [add_sub_cancel] at he
  rw [ha]
  exact he

theorem DensityGradientData.fisherCost_le (h : DensityGradientData μ f u)
    (hi : Integrable (fun x => fisherCost (f x) (u x) b) μ) :
    fisherCost (∫ x, f x ∂μ) (∫ x, u x ∂μ) b ≤ ∫ x, fisherCost (f x) (u x) b ∂μ := by
  rw [h.variance hi]
  exact le_add_of_nonneg_right (integral_nonneg_of_ae
    (h.nonneg.mono fun _ hx => fisherCost_nonneg hx _ _))

end JabinWang
