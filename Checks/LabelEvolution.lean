import Checks.LabelTest
import JabinWang.MarginalTest

/-!
# Exact persistence of the correlation of the distinguished pair
-/

namespace JabinWang
namespace Checks.Labels
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

variable {ρ q : ℝ → (Fin N → Cell 2) → ℝ} {a : Fin 2 ↪ Fin N} {s : ℝ}

noncomputable def decay : ℝ := 8 * π ^ 2 * diffusivity

noncomputable def backward (a : Fin 2 ↪ Fin N) (z : ℝ × (Fin N → Cell 2)) :=
  mode a z.2 * exp (decay * z.1)

theorem backward_test (a : Fin 2 ↪ Fin N) : MovingConfiguration (backward a) := by
  refine ⟨((mode_test a).1.comp contDiff_snd).mul (contDiff_const.mul contDiff_fst).exp,?_⟩
  intro s b x
  simp only [backward,(mode_test a).2.1 b x]

theorem backward_regular (a : Fin 2 ↪ Fin N) (z : ℝ × (Fin N → Cell 2)) :
    regularParticleTest shearBasis 0 diffusivity (backward a) z = 0 := by
  have ht := (((hasDerivAt_id' z.1).const_mul decay).exp).const_mul (mode a z.2)
  simp only [regularParticleTest,backward,ht.deriv,jointLaplacian_mul_const (mode_test a),
    laplacian,Pi.zero_apply,inner_zero_left,Finset.sum_const_zero]
  unfold decay
  ring

/-- The two observed labels retain a nonvanishing correlation even at
positive times. No uniqueness assumption is needed for this identity. -/
theorem moment_eq
    (he : ParticleEquationAt ρ q shearBasis 0 kernel diffusivity s)
    (hi : ρ 0 =ᵐ[Measure.pi fun _ => torusVolume 2] initial a) :
    (∫ x, q s x * mode a x ∂Measure.pi fun _ => torusVolume 2) = 9 / 20 * exp (-(decay * s)) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume 2)
  obtain ⟨hl,_,hb⟩ := he (backward a) (backward_test a)
  have hz : particleInteraction (particleLaw m ρ s) kernel shearBasis (backward a) = 0 :=
    interaction_zero_mul a (fun t => exp (decay * t)) _ hl
  have hi' : (∫ x, ρ 0 x * backward a (0,x) ∂m) = 9 / 20 := by
    refine (integral_congr_ae ?_).trans (initial_moment a)
    filter_upwards [hi] with x hx
    simp [backward,hx]
  rw [hz,hi'] at hb
  simp only [backward_regular,integral_zero,zero_add] at hb
  change 9 / 20 = ∫ x, q s x * (mode a x * exp (decay * s)) ∂m at hb
  simp only [← mul_assoc, integral_mul_const] at hb
  rw [exp_neg,← div_eq_mul_inv,eq_div_iff (exp_pos _).ne']
  exact hb.symm

theorem moment_ge (hs : s ∈ Icc 0 1)
    (he : ParticleEquationAt ρ q shearBasis 0 kernel diffusivity s)
    (hi : ρ 0 =ᵐ[Measure.pi fun _ => torusVolume 2] initial a) :
    2 / 5 ≤ ∫ x, q s x * mode a x ∂Measure.pi fun _ => torusVolume 2 := by
  have hd : 0 ≤ decay := by
    have := positive
    unfold decay
    positivity
  have hle := (mul_le_of_le_one_right hd hs.2).trans rate_bound
  rw [moment_eq he hi]
  nlinarith [Real.add_one_le_exp (-(decay * s))]

end Checks.Labels

end JabinWang
