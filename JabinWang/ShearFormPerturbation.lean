import JabinWang.ShearApproximablePower
import JabinWang.ShearFormProjection
import JabinWang.FieldFormSums

/-!
# Exact form approximation thresholds for perturbed shear fields
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

variable {m : ℕ} {a b r s t δ C : ℝ} {g u : Cell m → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}

theorem field_first (he : Orthonormal ℝ e) :
    fieldComponent (field e g) e 0 = g ∘ transverse :=
  funext (field_component he g)

theorem field_other (he : Orthonormal ℝ e) {j : Fin (m+1)} (hj : j ≠ 0) :
    fieldComponent (field e g) e j = fun _ => 0 := by
  funext x
  simp [fieldComponent,field,real_inner_smul_left,orthonormal_iff_ite.mp he,Ne.symm hj]

theorem field_approximable (he : Orthonormal ℝ e) (hg : Measurable g)
    (hp : ∀ b : Fin m → ℤ, Function.Periodic g (fun i => (b i : ℝ))) :
    FieldApproximable (field e g) e ↔ FormApproximable g := by
  rw [← approximable_transverse hg hp,← field_first he]
  refine ⟨fun h => h 0,fun h j => ?_⟩
  by_cases hj : j = 0
  · exact hj.symm ▸ h
  rw [field_other he hj]
  exact FormApproximable.zero

theorem field_form_components (he : Orthonormal ℝ e) (hg : Measurable g) :
    (∀ j, FormMultiplier (fieldComponent (field e g) e j)) ↔ FormMultiplier g := by
  rw [← form_transverse hg,← field_first he]
  refine ⟨fun h => h 0,fun h j => ?_⟩
  by_cases hj : j = 0
  · exact hj.symm ▸ h
  rw [field_other he hj]
  exact FormApproximable.zero.multiplier

/-- A transverse perturbation or an additional singular longitudinal
component is allowed, provided it is itself approximable in form norm. -/
theorem perturbed_thresholds (hm : 0 < m)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hg : Measurable g)
    (hp : ∀ b : Fin m → ℤ, Function.Periodic g (fun i => (b i : ℝ)))
    (hu : Controlled g a) (hl : Dominates g a)
    (hF : BoundedDivergence (field e g + H) f e) (hh : FieldApproximable H e) :
    ((∃ G, FieldApproximation (field e g + H) f e G) ↔ a < m ∧ a < 2) ∧
      ((∃ G, UniformFormApproximation (field e g + H) f e G) ↔ a < m ∧ a ≤ 2) := by
  constructor
  · rw [fieldApproximation_iff (by omega) e.orthonormal hF,hh.add_iff,
      field_approximable e.orthonormal hg hp,approximable_iff hm hg hp hu hl]
  rw [uniformFormApproximation_iff e hF,formMultiplier_norm_iff e hF,
    formComponents_add_iff (fun j => (hh j).multiplier),field_form_components e.orthonormal hg,
    form_iff hm hg hu hl]

end Shear

end

end JabinWang
