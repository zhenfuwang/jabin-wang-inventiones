import Checks.HeatObservation
import Checks.GibbsTheorem
import JabinWang.UniformRigidity

/-!
# A smooth horizontal shear for testing the role of exchangeability in (10)
-/

namespace JabinWang
namespace Checks.Labels
open MeasureTheory Set Real
open scoped ENNReal ContDiff RealInnerProductSpace

variable {N : ℕ}

noncomputable def sine (x : Cell 2) : ℝ := sin (x 1 * (2 * π))

noncomputable def speed (x : Cell 2) : ℝ := 2 * π * cosinePotential 1 x

noncomputable def field (i : Fin 2) (x : Cell 2) : ℝ := if i = 0 then speed x else 0

noncomputable def kernel : KernelDistribution 2 := functionKernel field

theorem sine_test : PeriodicTest sine := by
  refine ⟨((contDiff_apply ℝ ℝ (1 : Fin 2)).mul contDiff_const).sin,fun b x => ?_⟩
  simp only [sine,Pi.add_apply,add_mul,sin_add_int_mul_two_pi]

theorem speed_test : PeriodicTest speed :=
  ⟨contDiff_const.mul (cosine_pair (1 : Fin 2)).test.1,fun b x => by
    simp only [speed,(cosine_pair (1 : Fin 2)).test.2 b x]⟩

theorem sine_partial : cellPartial 1 sine = speed := by
  funext x
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul_const (2 * π)).sin
  rw [cellPartial,show fderiv ℝ sine x = _ from hd.fderiv]
  simp [speed,cosinePotential]
  ring

theorem speed_horizontal : cellPartial 0 speed = 0 := by
  funext x
  have hd := (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul_const (2 * π)).cos).const_mul (2 * π)
  rw [cellPartial,show fderiv ℝ speed x = _ from hd.fderiv]
  simp

theorem divergence : DivergenceFreeKernel kernel := by
  intro φ hφ
  have h := speed_test.parts hφ 0
  rw [speed_horizontal] at h
  simpa [kernel,kernelDiv,functionKernel,field,Fin.sum_univ_two] using h.symm

theorem potential : FrobeniusSize kernel 1 := by
  let V (i j : Fin 2) := if i = 0 ∧ j = 1 then sine else (0 : Cell 2 → ℝ)
  refine ⟨V,zero_le_one,?_,?_,?_,?_⟩
  · intro i φ hφ
    have h := sine_test.parts hφ 1
    rw [sine_partial] at h
    fin_cases i
    · simpa [kernel,functionKernel,field,V,Fin.sum_univ_two] using h
    · simp [kernel,functionKernel,field,V]
  · intro i j
    unfold V
    split
    · exact sine_test.1.continuous.measurable
    · exact measurable_const
  · intro i j
    unfold V
    split
    · exact sine_test.2
    · exact fun _ _ => rfl
  intro x
  simpa [V,Fin.sum_univ_two,sine] using sin_sq_le_one (x 1 * (2 * π))

theorem membership : NegSobolev kernel := ⟨1,potential.choose_spec.size⟩

theorem norm_pos : 0 < frobeniusNegativeNorm kernel := by
  have hu := membership.test_bound 0 (cosine_pair (1 : Fin 2)).test
  have he : kernel 0 (cosinePotential 1) = π := by
    simp only [kernel,functionKernel,field,if_true,speed,mul_assoc,← sq,
      integral_const_mul,cosine_second_moment]
    ring
  rw [he, abs_of_pos pi_pos] at hu
  exact lt_of_lt_of_le (pos_of_mul_pos_left (pi_pos.trans_le hu) (Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => norm_nonneg _)) membership.frobenius_bounds.1

end Checks.Labels

end JabinWang
