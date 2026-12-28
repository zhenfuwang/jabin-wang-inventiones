import JabinWang.ShearBarrierVariation
import JabinWang.ShearPowerLorentz
import JabinWang.ShearSliceMultiplier
import JabinWang.MultiplierDomination
import JabinWang.ShearInitialMoment
import JabinWang.ShearOccupation

/-!
# The exact multiplier threshold for shears comparable to powers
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


theorem line_multiplier {u : Cell 1 → ℝ} (hu : Measurable u)
    (hi : Integrable u (torusVolume 1)) : TorusMultiplier u := by
  let v := fun t : ℝ => u (fun _ => t)
  have hv : Measurable v := hu.comp (measurable_pi_lambda _ fun _ => measurable_id)
  have he : u = fun y : Cell 1 => v (y 0) := by
    funext y
    exact congrArg u (funext fun j => congrArg y (Subsingleton.elim j 0))
  have hx : Integrable v (volume.restrict (Ico 0 1)) := by
    apply ((torus_projection (0 : Fin 1)).integrable_comp hv.aestronglyMeasurable).mp
    exact hi.congr (ae_of_all _ fun y => congrFun he y)
  rw [he]
  exact coordinate_multiplier hx 0

/-- Necessity includes nonintegrability at and beyond the ambient dimension. -/
theorem power_multiplier_iff (hm : 0 < m) :
    TorusMultiplier (power (m := m) a) ↔ a < m ∧ a ≤ 1 := by
  constructor
  · intro h
    have hlt := (power_integrable_iff hm).mp h.integrable
    refine ⟨hlt,le_of_not_gt fun ha => ?_⟩
    have hx := multiplier_moment (power_measurable _ _) h
      (sub_nonneg.mpr hlt.le) (by linarith)
    simp only [Real.norm_of_nonneg (power_nonneg _ _)] at hx
    have hy := hx.congr (power_add hm _ _)
    rw [sub_add_cancel] at hy
    exact lt_irrefl (m:ℝ) ((power_integrable_iff hm).mp hy)
  rintro ⟨ha,hb⟩
  rcases (show 1 ≤ m from hm).eq_or_lt with h|h
  · subst m
    exact line_multiplier (power_measurable _ _) (power_integrable hm ha)
  exact power_multiplier h hb

theorem multiplier_iff (hm : 0 < m) (hg : Measurable g) (hu : Controlled g a)
    (hl : Dominates g a) : TorusMultiplier g ↔ a < m ∧ a ≤ 1 := by
  rw [← power_multiplier_iff hm]
  constructor
  · intro h
    obtain ⟨C,hC⟩ := hl
    refine h.dominated (power_measurable _ _) (C := C) ?_
    simpa only [Real.norm_of_nonneg (power_nonneg _ _)] using hC
  intro h
  obtain ⟨C,hC⟩ := hu
  refine h.dominated hg (C := C) ?_
  simpa only [Real.norm_of_nonneg (power_nonneg _ _)] using hC

theorem field_multiplier_iff (hm : 0 < m) (he : Orthonormal ℝ e) (hg : Measurable g)
    (hu : Controlled g a) (hl : Dominates g a) :
    FieldMultiplier (field e g) e ↔ a < m ∧ a ≤ 1 :=
  (field_multiplier he hg).trans (multiplier_iff hm hg hu hl)

theorem profile_multiplier_iff (hm : 0 < m) (he : Orthonormal ℝ e) (ht : 0 < t) :
    FieldMultiplier (field e (profile t a)) e ↔ a < m ∧ a ≤ 1 :=
  field_multiplier_iff hm he (profile_measurable _ _ _) (profile_controlled _ _ _)
    (profile_dominates m ht _)

end

end Shear

end JabinWang
