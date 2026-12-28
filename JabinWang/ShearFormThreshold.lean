import JabinWang.ShearFormMoment
import JabinWang.ShearMultiplier

/-!
# Exact quadratic form bounds for comparable power singularities
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}


theorem power_weak (hm : 0 < m) (ha : 0 < a) :
    WeakTail (torusVolume m) ((m:ℝ) / a) (power a) (2 ^ a) := by
  have he : (fun y : Cell m => |power 1 y| ^ a) = power a := by
    funext y
    rw [abs_of_nonneg (power_nonneg _ _),power,power,← Real.rpow_mul (radius_nonneg _)]
    ring_nf
  rw [← he]
  exact (power_lorentz hm le_rfl).weakTail.power ha

theorem power_form_iff (hm : 0 < m) :
    FormMultiplier (power (m := m) a) ↔ a < m ∧ a ≤ 2 := by
  constructor
  · intro h
    have hlt := (power_integrable_iff hm).mp h.choose_spec.integrable
    refine ⟨hlt,le_of_not_gt fun ha => ?_⟩
    have hx := form_moment (power_measurable _ _) h
      (sub_nonneg.mpr hlt.le) (by linarith)
    simp only [Real.norm_of_nonneg (power_nonneg _ _)] at hx
    have hy := hx.congr (power_add hm _ _)
    rw [sub_add_cancel] at hy
    exact lt_irrefl (m:ℝ) ((power_integrable_iff hm).mp hy)
  rintro ⟨ha,hb⟩
  rcases le_or_gt a 1 with h|h
  · exact ((power_multiplier_iff hm).mpr ⟨ha,h⟩).formMultiplier
  have hm' : 1 < m := by exact_mod_cast (h.trans ha)
  have hp := zero_lt_one.trans h
  exact (power_weak hm hp).formMultiplier_of_ge hm' ((one_lt_div hp).mpr ha)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp hb)

/-- The form estimate holds exactly through the inverse square, subject
to integrability. In transverse dimension two this excludes the endpoint. -/
theorem form_iff (hm : 0 < m) (hg : Measurable g) (hu : Controlled g a)
    (hl : Dominates g a) : FormMultiplier g ↔ a < m ∧ a ≤ 2 := by
  rw [← power_form_iff hm]
  constructor
  · intro h
    obtain ⟨C,hC⟩ := hl
    refine h.dominated (power_measurable _ _) (D := C) ?_
    simpa only [Real.norm_of_nonneg (power_nonneg _ _)] using hC
  intro h
  obtain ⟨C,hC⟩ := hu
  refine h.dominated hg (D := C) ?_
  simpa only [Real.norm_of_nonneg (power_nonneg _ _)] using hC

end

end Shear

end JabinWang
