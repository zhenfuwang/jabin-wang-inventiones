import Mathlib.Analysis.Real.Pi.Bounds
import Checks.LabelLaplacian
import JabinWang.PrefixEquation

/-!
# Testing the particle equation against one relative Fourier mode
-/

namespace JabinWang
namespace Checks.Labels
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

open Filter
open scoped Topology

noncomputable def diffusivity : ℝ := 1 / 10000

theorem positive : 0 < diffusivity := by norm_num [diffusivity]

variable (a : Fin 2 ↪ Fin N)

noncomputable def test (z : ℝ × (Fin N → Cell 2)) : ℝ := mode a z.2 * (1 - z.1)

theorem moving : MovingConfiguration (test a) := by
  refine ⟨((mode_test a).1.comp contDiff_snd).mul (contDiff_const.sub contDiff_fst),?_⟩
  intro s b x
  simp only [test,(mode_test a).2.1 b x]

theorem interaction_zero_mul (η : ℝ → ℝ) (μ : Measure (ℝ × (Fin N → Cell 2)))
    (hl : PairLimits μ kernel shearBasis (movingTest shearBasis (fun z => mode a z.2 * η z.1))) :
    particleInteraction μ kernel shearBasis (fun z => mode a z.2 * η z.1) = 0 := by
  have hg (i : Fin N) (z : ℝ × (Fin N → Cell 2)) :
      ⟪(movingTest shearBasis (fun z => mode a z.2 * η z.1)).grad i z,shearBasis 0⟫ = 0 := by
    simp only [movingTest,configuration_grad_mul_const (mode_test a),real_inner_smul_left]
    have h : ⟪(configurationTest shearBasis (mode a)).grad i z,shearBasis 0⟫ =
        jointPartial i 0 (mode a) z.2 := by
      simp [configurationTest,inner_add_left,real_inner_smul_left,orthonormal_iff_ite.mp
        shearBasis_orthonormal,jointPartial]
    rw [h,horizontal,Pi.zero_apply,mul_zero]
  unfold particleInteraction
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  refine tendsto_nhds_unique (hl i j) ?_
  by_cases hj : j = 0
  · subst j
    simp [pairRow,hg]
  · simp [pairRow,regularizedAction,kernel,functionKernel,field,hj]

theorem interaction_zero (μ : Measure (ℝ × (Fin N → Cell 2)))
    (hl : PairLimits μ kernel shearBasis (movingTest shearBasis (test a))) :
    particleInteraction μ kernel shearBasis (test a) = 0 :=
  interaction_zero_mul a (fun t => 1 - t) μ hl

theorem regular (z : ℝ × (Fin N → Cell 2)) :
    regularParticleTest shearBasis 0 diffusivity (test a) z =
      -mode a z.2 - (8 * π ^ 2 * diffusivity) * mode a z.2 * (1 - z.1) := by
  have ht := ((hasDerivAt_id' z.1).const_sub 1).const_mul (mode a z.2)
  simp only [regularParticleTest,test,ht.deriv,jointLaplacian_mul_const (mode_test a),
    laplacian,Pi.zero_apply,inner_zero_left,Finset.sum_const_zero]
  ring

theorem rate_bound : 8 * π ^ 2 * diffusivity ≤ 1 / 20 := by
  unfold diffusivity
  nlinarith [pi_lt_four,pi_pos]

theorem regular_lower (z : ℝ × (Fin N → Cell 2)) (hz : z.1 ∈ Icc 0 1) :
    -(regularParticleTest shearBasis 0 diffusivity (test a) z) ≤ mode a z.2 + 1 / 20 := by
  have hb := rate_bound
  have hm := (abs_le.mp (mode_abs a z.2)).2
  have hc := positive
  have hx : mode a z.2 * (1 - z.1) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hz.2) hm).trans (sub_le_self _ hz.1)
  have hu := (mul_le_of_le_one_right (show 0 ≤ 8 * π ^ 2 * diffusivity by positivity) hx).trans hb
  rw [regular]
  linarith

end Checks.Labels

end JabinWang
