import JabinWang.TorusMultiplier

/-!
# Multiplier estimates under affine domination
-/

namespace JabinWang

open MeasureTheory

namespace TorusMultiplier

variable {m : ℕ} {u g : Cell m → ℝ}

theorem const_mul (h : TorusMultiplier g) (a : ℝ) :
    TorusMultiplier (fun y => a * g y) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨h.integrable.const_mul a,|a| * C,by positivity,fun φ hφ => ?_⟩
  simp only [mul_assoc,abs_mul a,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb φ hφ) (abs_nonneg _)

theorem dominated (h : TorusMultiplier g) (hu : Measurable u) {C : ℝ}
    (hb : ∀ᵐ y ∂torusVolume m, ‖u y‖ ≤ C * (1 + ‖g y‖)) : TorusMultiplier u := by
  have ho : TorusMultiplier (fun _ : Cell m => (1:ℝ)) := of_top (memLp_const _)
  apply ((ho.add h.absolute).const_mul C).mono hu.aestronglyMeasurable
  filter_upwards [hb] with y hy
  simp only [Real.norm_eq_abs] at hy
  exact hy.trans (le_abs_self _)

end TorusMultiplier

end JabinWang
