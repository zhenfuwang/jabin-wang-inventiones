import JabinWang.CriticalChaos
import JabinWang.ShearWeakPower
import Checks.FormExistence
import Checks.ShiftedMoments

/-!
# Weak critical and inverse square drifts with a transverse interaction
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


variable {N : ℕ} {T σ : ℝ}

def endpointField := field (m := 3) basis (power (3/2))

theorem endpoint_div : BoundedDivergence endpointField 0 basis :=
  divergence basis.orthonormal (power_measurable _ _) (power_periodic _)
    (power_integrable (by decide : 0 < 3) (by norm_num))

theorem endpoint_speed :
    WeakTail (torusVolume 4) ((4:ℝ)/2) (fun x => ‖endpointField x‖) ((2:ℝ) ^ (3/2:ℝ)) ∧
      ¬ MemLp endpointField (ENNReal.ofReal ((4:ℝ)/2)) (torusVolume 4) := by
  unfold endpointField
  rw [weak_speed basis.orthonormal (power_measurable _ _),
    field_mem_iff basis.orthonormal (power_measurable _ _) endpoint_div.measurable]
  convert power_endpoint (by decide : 0 < 3) (by norm_num : (0:ℝ) < 3/2) using 1 <;> norm_num

theorem endpoint_existence (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    {p : State N 3 → ℝ} (hp : FiniteEntropyDensity (base N 3) p) :
    ∃ ρ w, Theorem1Solution p ρ w basis endpointField 0 crossKernel σ σ T ∧
      ShiftedControl p ρ T (currentCoefficient N crossKernel 0 σ T) :=
  theorem1_from_initial_weak_critical hN hT hσ le_rfl basis cross_data.1 cross_data.2.1
    endpoint_div (by decide) endpoint_speed.1 hp.nonneg hp.mass
    ((absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite)

def criticalCompression (x : Cell 4) :=
  field (m := 3) basis (power 2) x + sine 1 x • basis 1

theorem criticalCompression_div : BoundedDivergence criticalCompression compressionRate basis := by
  have h := divergence basis.orthonormal (power_measurable 3 2) (power_periodic _)
    (power_integrable (by decide : 0 < 3) (by norm_num))
  simpa only [Pi.zero_apply,zero_add,sine_partial,if_true,criticalCompression,compressionRate]
    using h.add_component basis.orthonormal (sine_test 1) 1

theorem criticalCompression_first : fieldComponent criticalCompression basis 0 = inverseSquare := by
  funext x
  simp [fieldComponent,criticalCompression,inverseSquare,field,inner_add_left,real_inner_smul_left,
    orthonormal_iff_ite.mp basis.orthonormal]

theorem criticalCompression_form : FormMultiplier (fun x => ‖criticalCompression x‖) := by
  refine inverseSquare_form.dominated criticalCompression_div.measurable.norm.measurable
    (D := 1) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _),one_mul,add_comm,criticalCompression]
  refine (norm_add_le _ _).trans (add_le_add (norm_field basis.orthonormal _ _).le ?_)
  rw [norm_smul,basis.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs]
  exact sine_bound _ _

theorem criticalCompression_outside :
    ¬ ∃ B, WeakTail (torusVolume 4) ((4:ℝ)/2) (fun x => ‖criticalCompression x‖) B := by
  rintro ⟨B,h⟩
  have he (x) : |‖field (m := 3) basis (power 2) x‖| ≤ |‖criticalCompression x‖| := by
    rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _),
      norm_field basis.orthonormal,Real.norm_eq_abs]
    have hx := abs_real_inner_le_norm (criticalCompression x) (basis 0)
    rw [basis.orthonormal.norm_eq_one,mul_one,← fieldComponent,criticalCompression_first] at hx
    exact hx
  have hm : Measurable (fun x => ‖field (m := 3) basis (power 2) x‖) := by
    simp only [norm_field basis.orthonormal]
    exact ((power_measurable 3 2).comp (transverse_preserving 3).measurable).norm
  have hw := (weak_speed basis.orthonormal (power_measurable 3 2)).mp (h.of_domination hm he)
  have hbad := (power_weak_iff (by decide : 0 < 3) (by norm_num : (0:ℝ) < 2)
    (by norm_num : (0:ℝ) < 4/2)).mp ⟨B,hw⟩
  norm_num at hbad

theorem inverseSquare_existence (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    {p : State N 3 → ℝ} (hp : FiniteEntropyDensity (base N 3) p) :
    ∃ ρ w, Theorem1Solution p ρ w basis criticalCompression compressionRate crossKernel σ σ T ∧
      ShiftedControl p ρ T (currentCoefficient N crossKernel compressionRate σ T) :=
  theorem1_from_initial_of_form_bound hN hT hσ le_rfl basis cross_data.1 cross_data.2.1
    criticalCompression_div criticalCompression_form hp.nonneg hp.mass
    ((absoluteKL_formula hp.nonneg hp.mass).1.mpr hp.finite)

end

end Checks.ShearBoundary

end JabinWang
