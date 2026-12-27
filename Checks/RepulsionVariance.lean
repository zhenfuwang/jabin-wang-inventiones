import Checks.RepulsionLaplacian
import JabinWang.JointSections

/-!
# The mean squared force at the uniform product
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

theorem covariance (j : Fin d) (i l m : Fin N) :
    (∫ x, sine j (x i - x l) * sine j (x i - x m) ∂base N d) =
      if l = i then 0 else if m = l then 1/2 else 0 := by
  by_cases hl : l = i
  · subst l
    simp [sine]
  have hi := joint_integrable (joint_product (pair_sine j i l) (pair_sine j i m))
  have hh : i ≠ l := Ne.symm hl
  rw [if_neg hl]
  refine Eq.trans (integral_eq_of_update (torusVolume d) (g := fun _ =>
    if m = l then 1/2 else 0) l hi (integrable_const _) ?_) (by simp)
  intro x
  by_cases hm : m = l
  · subst m
    have hq : ∀ b : Fin d → ℤ, Function.Periodic (fun x => sine j x ^ 2)
        (fun k => (b k : ℝ)) := fun b y => congrArg (fun t : ℝ => t^2) ((sine_test j).2 b y)
    simp only [Function.update_of_ne hh, Function.update_self, ← sq, if_true]
    rw [integral_cell_sub hq (x i), (sin_mode j).second]
    simp
  · simp only [Function.update_of_ne hh, Function.update_self, Function.update_of_ne hm,
      if_neg hm, integral_mul_const, integral_cell_sub (sine_test j).2 (x i),
      (sin_mode j).mean, zero_mul, integral_zero]

theorem row_variance (j : Fin d) (i : Fin N) :
    (∫ x, row j i x ^ 2 ∂base N d) = ((N:ℝ)-1)/2 := by
  have hi (l m : Fin N) := joint_integrable (joint_product (pair_sine j i l) (pair_sine j i m))
  have hx (x : Fin N → Cell d) : row j i x ^ 2 =
      ∑ l, ∑ m, sine j (x i - x l) * sine j (x i - x m) := by
    rw [sq, row, sum_mul]
    simp only [mul_sum]
  simp_rw [hx]
  rw [integral_finset_sum _ (fun l _ => integrable_finset_sum _ (fun m _ => hi l m))]
  have hb (l : Fin N) :
      (∫ x, ∑ m, sine j (x i - x l) * sine j (x i - x m) ∂base N d) =
        1/2 - if l = i then 1/2 else 0 := by
    rw [integral_finset_sum _ (fun m _ => hi l m)]
    simp_rw [covariance j i l]
    by_cases h : l = i <;> simp [h]
  simp_rw [hb]
  simp [sum_sub_distrib]
  ring

theorem mean_force (hN : 0 < N) (j : Fin d) :
    (∫ x, forceSquare (potential j) x ∂base N d) = rate * ((N:ℝ)-1) / N := by
  have hi (i : Fin N) (_ : i ∈ Finset.univ) :=
    ((JointPeriodicTest.observable (row_test j i)).pow 2).integrable (base N d)
  simp_rw [force_eq]
  rw [integral_div, integral_const_mul, integral_finset_sum _ hi]
  simp_rw [row_variance]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem uniform_strength (hN : 1 < N) (j : Fin d) :
    rate / 2 ≤ ∫ x, forceSquare (potential j) x ∂base N d := by
  have ht : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [mean_force (zero_lt_one.trans hN), le_div_iff₀ (by linarith : 0 < (N:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left ht rate_pos.le]

noncomputable def interaction (j : Fin d) : KernelDistribution d :=
  functionKernel (gibbsKernel (repulsiveCosine j))

/-- All constants are independent of N, including the lower bound
for the uniform expectation of the squared force. -/
theorem mode (hN : 1 < N) (j : Fin d) :
    ∃ B, RepulsivePotential (interaction j) (gibbsKernel (repulsiveCosine j))
      (potential (N := N) j) B rate (rate/2) (2*rate) 4 := by
  have hn := zero_lt_one.trans hN
  obtain ⟨B,_,hb⟩ := (repulsive_pair j).split
  exact ⟨B, ⟨⟨hb, potential_test j, fun i k x => partial_eq j k i x⟩,
    rate_pos, half_pos rate_pos, mul_pos (by norm_num) rate_pos, by norm_num,
    centered hn j, laplacian hn j, ceiling j, second hn j, uniform_strength hN j, force_bound hn j⟩⟩

end Checks.Repulsion

end JabinWang
