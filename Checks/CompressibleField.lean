import Checks.HeatTensors
import JabinWang.DivergencePerturbation

/-!
# An unbounded external field with nonzero divergence

Let p be the common initial heat profile. Add its vertical logarithmic
derivative to the singular shear. The horizontal velocity still has no
second moment, while the divergence is smooth and bounded.
-/

namespace JabinWang.Checks.Compressible
open MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable def profile : Cell 2 → ℝ := heatProfile 1 0

theorem profile_test : PeriodicTest profile := (heat_reference zero_lt_one 0).slice 0

theorem profile_bounds (x : Cell 2) : 1 / 2 ≤ profile x ∧ profile x ≤ 3 / 2 :=
  heat_bounds zero_lt_one le_rfl x

theorem profile_pos (x : Cell 2) : 0 < profile x :=
  lt_of_lt_of_le (by norm_num) (profile_bounds x).1

theorem profile_mass : ∫ x, profile x ∂torusVolume 2 = 1 :=
  (heat_reference zero_lt_one 0).mass 0 (by simp)

theorem profile_formula (x : Cell 2) : profile x = 1 + cosinePotential 1 x / 2 := by
  simp [profile, heatProfile, heatAmplitude]
  ring

noncomputable def vertical (x : Cell 2) := cellPartial 1 profile x / profile x

theorem vertical_test : PeriodicTest vertical := by
  have h := profile_test
  exact ⟨(h.partial 1).1.div h.1 (fun x => (profile_pos x).ne'),
    fun b x => by simp only [vertical, h.2 b x, (h.partial 1).2 b x]⟩

noncomputable def field (x : Cell 2) :=
  shearField singularProfile x + vertical x • shearBasis 1

noncomputable def divergence := cellPartial 1 vertical

theorem divergence_test : PeriodicTest divergence := vertical_test.partial 1

theorem bounded : BoundedDivergence field divergence shearBasis := by
  simpa only [Pi.zero_apply, zero_add] using
    (singularShear_current 1).1.add_component shearBasis_orthonormal vertical_test 1

theorem not_memLp : ¬ MemLp field 2 (torusVolume 2) := by
  intro h
  have hc : Continuous (fun x => vertical x • shearBasis 1) :=
    vertical_test.1.continuous.smul continuous_const
  obtain ⟨B, hb⟩ := vertical_test.bounded
  have hi : MemLp (fun x => vertical x • shearBasis 1) 2 (torusVolume 2) := by
    refine MemLp.of_bound hc.aestronglyMeasurable B (ae_of_all _ fun x => ?_)
    rw [norm_smul, shearBasis_orthonormal.norm_eq_one, mul_one]
    exact hb x
  apply shearField_not_memLp singularProfile_measurable singularProfile_cell_not_memLp
  exact (h.sub hi).ae_eq (ae_of_all _ fun x => add_sub_cancel_right _ _)

theorem flux (x : Cell 2) : vertical x * profile x = cellPartial 1 profile x :=
  div_mul_cancel₀ _ (profile_pos x).ne'

theorem profile_horizontal : cellPartial 0 profile = 0 := heat_horizontal 1 0

theorem profile_vertical (x : Cell 2) :
    cellPartial 1 profile x = -π * Real.sin (x 1 * (2 * π)) := by
  rw [profile, heat_vertical]
  simp [heatAmplitude]

theorem profile_second (x : Cell 2) :
    cellPartial 1 (cellPartial 1 profile) x = -(2 * π ^ 2) * cosinePotential 1 x := by
  have hd := (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul_const (2 * π)).sin).const_mul (-π)
  rw [show cellPartial 1 profile = _ from funext profile_vertical, cellPartial, hd.fderiv]
  simp [cosinePotential]
  ring

theorem partial_product {u v : Cell 2 → ℝ} (hu : PeriodicTest u) (hv : PeriodicTest v)
    (j : Fin 2) (x : Cell 2) :
    cellPartial j (fun y => u y * v y) x = cellPartial j u x * v x + u x * cellPartial j v x := by
  simp only [cellPartial, fderiv_fun_mul (hu.1.differentiable (by simp) x)
    (hv.1.differentiable (by simp) x), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem divergence_identity (x : Cell 2) :
    divergence x * profile x + vertical x * cellPartial 1 profile x =
      cellPartial 1 (cellPartial 1 profile) x := by
  have h := partial_product vertical_test profile_test 1 x
  rw [funext flux] at h
  exact h.symm

end JabinWang.Checks.Compressible
