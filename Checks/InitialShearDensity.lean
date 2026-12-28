import Checks.Drift.Shear
import JabinWang.PeriodicProjectedInitial

/-!
# A finite-entropy initial profile with a divergent shear moment
-/

namespace JabinWang
namespace Checks.InitialShear

open MeasureTheory Set Real PeriodicFlow
open scoped ENNReal Topology RealInnerProductSpace

variable {N k : ℕ} {T σ s : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

/-- A probability density proportional to the singular shear profile. -/
noncomputable def profile (x : ℝ) := singularProfile x / 2

theorem profile_measurable : Measurable profile := singularProfile_measurable.div_const _

theorem profile_nonneg (x : ℝ) : 0 ≤ profile x :=
  div_nonneg (rpow_nonneg (Int.fract_nonneg x) _) (by norm_num)

theorem profile_identification {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    profile x = 1 / (2 * √x) := by
  rw [profile,singularProfile,Int.fract_eq_self.mpr hx,neg_div,Real.rpow_neg hx.1,← sqrt_eq_rpow]
  ring

local notation "m" => volume.restrict (Ico (0 : ℝ) 1)

private theorem integrate_positive {f g : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt f (g x) x) (hp : ∀ x ∈ Ioo 0 1, 0 ≤ g x) :
    Integrable g m ∧ (∫ x, g x ∂m) = f 1 - f 0 := by
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hp
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi)
  rw [intervalIntegral.integral_of_le zero_le_one] at hv
  rw [restrict_Ico_eq_restrict_Ioc]
  exact ⟨hi,hv⟩

theorem profile_mass : (∫ x, profile x ∂m) = 1 := by
  have hd (x) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt Real.sqrt (profile x) x := by
    rw [profile_identification (Ioo_subset_Ico_self hx)]
    exact Real.hasDerivAt_sqrt hx.1.ne'
  simpa using (integrate_positive continuous_sqrt.continuousOn hd
    (fun x _ => profile_nonneg x)).2

theorem profile_entropy :
    Integrable (fun x => profile x * log (profile x)) m ∧
    (∫ x, profile x * log (profile x) ∂m) = 1 - log 2 := by
  let f := fun x : ℝ => √x - √x * log (√x)
  let g := fun x => profile x * (-log (√x))
  have hc : Continuous f := continuous_sqrt.sub (continuous_mul_log.comp continuous_sqrt)
  have hd (x) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g x) x := by
    have h := Real.hasDerivAt_sqrt hx.1.ne'
    have hv := h.sub ((hasDerivAt_mul_log (sqrt_pos.mpr hx.1).ne').comp x h)
    convert hv using 1
    rw [show g x = profile x * (-log (√x)) from rfl,profile_identification (Ioo_subset_Ico_self hx)]
    ring
  have hp (x) (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ g x := by
    apply mul_nonneg (profile_nonneg x)
    exact neg_nonneg.mpr (log_nonpos (sqrt_nonneg _) (by simpa using sqrt_le_sqrt hx.2.le))
  obtain ⟨hi,he⟩ := integrate_positive hc.continuousOn hd hp
  have hh : Integrable profile m := integrable_of_integral_eq_one profile_mass
  have h : (fun x => profile x * log (profile x)) =ᵐ[m]
      fun x => g x - profile x * log 2 := by
    rw [restrict_Ico_eq_restrict_Ioc,← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    unfold g
    rw [profile_identification (Ioo_subset_Ico_self hx),one_div,Real.log_inv,
      Real.log_mul (by norm_num) (sqrt_pos.mpr hx.1).ne']
    ring
  refine ⟨(hi.sub (hh.mul_const _)).congr h.symm,?_⟩
  rw [integral_congr_ae h,integral_sub hi (hh.mul_const _),integral_mul_const,profile_mass,he]
  simp [f]

end Checks.InitialShear

end JabinWang
