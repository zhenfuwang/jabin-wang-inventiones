import Checks.HeatObservation
import JabinWang.RepulsiveRate

/-!
# Centering the cosine interaction at the independent uniform law
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

noncomputable def sine (j : Fin d) (x : Cell d) := sin (x j * (2 * π))

noncomputable def potential (j : Fin d) (x : Fin N → Cell d) :=
  gibbsEnergy (repulsiveCosine j) x + 1

noncomputable def rate := 2 * (2 * π)^2

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem sine_test (j : Fin d) : PeriodicTest (sine j) := by
  refine ⟨((contDiff_apply ℝ ℝ j).mul contDiff_const).sin, fun a x => ?_⟩
  simp only [sine, Pi.add_apply, add_mul, sin_add_int_mul_two_pi]

theorem cos_mode (j : Fin d) : CenteredMode (torusVolume d) (cosinePotential j) := by
  refine ⟨(cosine_pair j).test.1.continuous.measurable, fun _ => abs_cos_le_one _,
    ?_,cosine_second_moment j⟩
  simpa [repulsiveCosine,integral_neg] using repulsive_mean j

theorem sin_mode (j : Fin d) : CenteredMode (torusVolume d) (sine j) := by
  have ht := sine_test j
  refine ⟨ht.1.continuous.measurable, fun _ => abs_sin_le_one _, ?_, ?_⟩
  · have he (x : Cell d) : sine j (x + fun _ => 1/2) = -sine j x := by
      simp only [sine, Pi.add_apply, show (x j + 1/2) * (2*π) = x j * (2*π) + π by ring,
        sin_add_pi]
    have h := integral_cell_shift ht.2 (fun _ => 1/2)
    simp_rw [he, integral_neg] at h
    linarith
  · have hd (x : Cell d) : (sine j x)^2 = 1 - (cosinePotential j x)^2 := by
      exact eq_sub_of_add_eq (sin_sq_add_cos_sq _)
    simp_rw [hd]
    rw [integral_sub (integrable_const _) (((cos_mode j).observable.pow 2).integrable _),
      cosine_second_moment, integral_const]
    norm_num

theorem potential_test (j : Fin d) : JointPeriodicTest (potential (N := N) j) := by
  have ht := (repulsive_pair j).energy_test N
  exact joint_of_periodic (ht.1.add contDiff_const) fun a x => by simp [potential, ht.2.1 a x]

theorem centered (hN : 0 < N) (j : Fin d) :
    (∫ x, potential j x ∂base N d) = 0 := by
  have hh := repulsive_pair j
  have hi := (JointPeriodicTest.observable (hh.energy_test N)).integrable (base N d)
  unfold potential
  rw [integral_add hi (integrable_const 1), hh.energy_mean (repulsive_mean j) hN]
  simp [repulsiveCosine,cosinePotential]

theorem deficit (j : Fin d) (x : Fin N → Cell d) :
    1 - potential j x = ((tensorSum N (cosinePotential j) x)^2 + (tensorSum N (sine j) x)^2) / N := by
  rw [potential, repulsive_energy]
  unfold tensorSum cosinePotential sine
  ring

theorem ceiling (j : Fin d) (x : Fin N → Cell d) : potential j x ≤ 1 := by
  rw [← sub_nonneg, deficit]
  positivity

theorem kernel (j k : Fin d) (x : Cell d) :
    gibbsKernel (repulsiveCosine j) k x = if j = k then 4 * π * sine j x else 0 := by
  have hd := (((hasFDerivAt_apply (𝕜 := ℝ) j x).mul_const (2 * π)).cos).neg
  rw [gibbsKernel, cellPartial, show fderiv ℝ (repulsiveCosine j) x = _ from hd.fderiv]
  by_cases h : j = k <;> simp [h, sine]
  ring

theorem partial_eq (j k : Fin d) (i : Fin N) (x : Fin N → Cell d) :
    jointPartial i k (potential j) x =
      particleRow (gibbsKernel (repulsiveCosine j) k) i (0, x) := by
  rw [← (repulsive_pair j).energy_partial i k x]
  unfold potential jointPartial
  rw [fderiv_add_const]

end Checks.Repulsion

end JabinWang
