import Checks.LabelTest
import Checks.LabelObservable

/-!
# A lower bound valid for every entropy solution
-/

namespace JabinWang
namespace Checks.Labels
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

variable {ρ q : ℝ → (Fin N → Cell 2) → ℝ} {a : Fin 2 ↪ Fin N}

/-- An integral bound uses only (6), the initial moment and the mass.
The terminal law drops out of the identity because the test vanishes at one. -/
theorem moment_lower
    (he : ParticleEquationAt ρ q shearBasis 0 kernel diffusivity 1)
    (hi : ρ 0 =ᵐ[Measure.pi fun _ => torusVolume 2] initial a)
    (hm : IsProbabilityMeasure (particleLaw (Measure.pi fun _ => torusVolume 2) ρ 1)) :
    2 / 5 ≤ ∫ z, mode a z.2 ∂particleLaw (Measure.pi fun _ => torusVolume 2) ρ 1 := by
  let m := Measure.pi (fun _ : Fin N => torusVolume 2)
  let μ := particleLaw m ρ 1
  let g := regularParticleTest shearBasis 0 diffusivity (test a)
  obtain ⟨hl,hg,hbal⟩ := he (test a) (moving a)
  have hi' : (∫ x, ρ 0 x * test a (0,x) ∂m) = 9 / 20 := by
    refine (integral_congr_ae ?_).trans (initial_moment a)
    filter_upwards [hi] with x hx
    simp only [test,hx,sub_zero,mul_one]
  rw [interaction_zero a μ hl,hi'] at hbal
  have hv : (∫ x, q 1 x * test a (1,x) ∂m) = 0 := by simp [test]
  rw [hv,add_zero] at hbal
  change (∫ z, g z ∂μ) + 9 / 20 = 0 at hbal
  have hle : (∫ z, -g z ∂μ) ≤ ∫ z, mode a z.2 + 1 / 20 ∂μ := by
    apply integral_mono_ae hg.neg ((mode_integrable a μ).add (integrable_const _))
    have ht := particleLaw_ae_first ρ (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
      (ae_restrict_mem measurableSet_Icc)
    filter_upwards [ht] with z hz using regular_lower a z hz
  rw [integral_neg,integral_add (mode_integrable a μ) (integrable_const _),
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hle
  change 2 / 5 ≤ ∫ z, mode a z.2 ∂μ
  linarith

theorem action_lower (h : EntropySolution ρ shearBasis 0 0 kernel diffusivity 1)
    (hi : ρ 0 =ᵐ[Measure.pi fun _ => torusVolume 2] initial a) :
    12 / 5 < pairKernelNorm (marginalLaw ρ 1 a) (fun _ _ => 1) kernel := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let m := Measure.pi (fun _ : Fin N => torusVolume 2)
  have hn : 0 < N := (Nat.zero_le _).trans_lt (a 0).isLt
  have h0 : absoluteKL m (ρ 0) ≠ ∞ := (densityKL_congr hi (ae_eq_refl _)).trans_ne
    (initial_entropy a).1
  have hf := zero_field shearBasis
  obtain ⟨q,hv,hq,_,ht⟩ :=
    h.choose_spec.selection hn one_pos positive e membership divergence.div_mem hf h0
  have hs := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have he := hq.equation_at one_pos positive e membership divergence.div_mem hf.measurable h0
    hv ht hs (fun _ => integrable_zero _ _ _)
  haveI hm : IsProbabilityMeasure (particleLaw m ρ 1) := by
    constructor
    rw [hv.law le_rfl,particleLaw_mass hq.measurable hq.nonneg hq.mass,ENNReal.ofReal_one]
  have hu := moment_lower he hi hm
  obtain ⟨_,hp,_⟩ := proposition1_ten_average hn one_pos positive le_rfl e membership
    divergence.div_mem hf h0 h unit_test hs
  have hl := hv.labels hq.nonneg hq.mass hs a
  rw [← hv.law le_rfl] at hl
  refine lt_of_lt_of_le ?_ (norm_lower hl (hp a))
  exact lt_of_lt_of_le (by linarith [pi_gt_three] : 12 / 5 < 2 * π * (2 / 5))
    (mul_le_mul_of_nonneg_left hu (by positivity))

end Checks.Labels

end JabinWang
