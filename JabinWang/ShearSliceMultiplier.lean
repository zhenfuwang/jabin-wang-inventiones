import JabinWang.ShearSliceIntegral
import JabinWang.FieldMultiplier

/-!
# Equivalence of transverse and physical multiplier estimates
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m : ℕ} {u g : Cell m → ℝ} {φ : Cell (m+1) → ℝ}

/-- Integrate a transverse multiplier inequality at fixed longitudinal coordinate.
The same constant works in the enlarged dimension. -/
theorem multiplier_lift (h : TorusMultiplier g) :
    TorusMultiplier (g ∘ transverse) := by
  have hi := (transverse_preserving m).integrable_comp_of_integrable h.integrable
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨hi,C,hC,fun φ hφ => ?_⟩
  obtain ⟨hp,he⟩ := slice_integral (hφ.integrable_mul_right hi).abs
  obtain ⟨hq,hf⟩ := slice_integral hφ.integrable.abs
  obtain ⟨hr,hd⟩ := slice_variation hφ
  have hu := integral_mono hp ((hq.add hr).const_mul C) (fun t => by
    simp only [Pi.add_apply,Function.comp_apply,atLevel,transverse_insert]
    exact hb _ (slice_test hφ t))
  rw [he,integral_const_mul,integral_add' hq hr,hf] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hC)

theorem multiplier_transverse (hg : Measurable g) :
    TorusMultiplier (g ∘ transverse) ↔ TorusMultiplier g := by
  refine ⟨fun h => ?_,multiplier_lift⟩
  have hm := transverse_preserving m
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨(hm.integrable_comp hg.aestronglyMeasurable).mp h.integrable,C,hC,fun u hu => ?_⟩
  have hv := hb _ (transverse_test hu)
  have hx := hu.1.continuous.measurable
  rw [transverse_variation hu] at hv
  have hg' := integral_preserving hm (hg.mul hx).norm
  have hu' := integral_preserving hm hx.norm
  simp only [Real.norm_eq_abs] at hg' hu'
  rw [← hg',← hu']
  exact hv

/-- For orthonormal directions the multiplier condition on a shear is
exactly the scalar condition on the transverse torus. -/
theorem field_multiplier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : Fin (m+1) → E} (he : Orthonormal ℝ e) (hg : Measurable g) :
    FieldMultiplier (field e g) e ↔ TorusMultiplier g := by
  constructor
  · intro h
    apply (multiplier_transverse hg).mp
    have heq : fieldComponent (field e g) e 0 = g ∘ transverse := by
      funext x
      simp [fieldComponent,field,real_inner_smul_left,orthonormal_iff_ite.mp he]
    exact heq ▸ h 0
  intro h
  refine FieldMultiplier.of_norm (F := field e g) he
    ((hg.comp (transverse_preserving m).measurable).stronglyMeasurable.smul
      (stronglyMeasurable_const (b := e 0))) ?_
  simp only [norm_field he,Real.norm_eq_abs]
  exact (multiplier_lift h).absolute

end

end Shear

end JabinWang
