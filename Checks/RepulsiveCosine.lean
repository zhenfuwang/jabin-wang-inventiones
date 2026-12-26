import Checks.CosinePotential
import Checks.GibbsEntropy
import Checks.StrictEntropy

/-!
# Repulsive cosine interaction

The energy is the negative squared length of the sum of the phase
vectors, divided by the particle count. This gives non-product laws
with strictly positive normalized relative entropy bounded by 1/N.
-/

namespace JabinWang.Checks
open MeasureTheory Finset Real
open scoped ENNReal

variable {d N : ℕ}

noncomputable def repulsiveCosine (j : Fin d) : Cell d → ℝ := -cosinePotential j

theorem repulsive_pair (j : Fin d) : PairPotential (repulsiveCosine j) :=
  ⟨⟨(cosine_pair j).test.1.neg, fun b x => congrArg Neg.neg ((cosine_pair j).test.2 b x)⟩,
    fun x => congrArg Neg.neg ((cosine_pair j).even x)⟩

theorem repulsive_mean (j : Fin d) : ∫ x, repulsiveCosine j x ∂torusVolume d = 0 := by
  have he (x : Cell d) : repulsiveCosine j (x + fun _ => 1 / 2) = -repulsiveCosine j x := by
    simp only [repulsiveCosine, Pi.neg_apply, cosinePotential, Pi.add_apply,
      show (x j + 1 / 2) * (2 * π) = x j * (2 * π) + π by ring, cos_add_pi]
  have h := integral_cell_shift (repulsive_pair j).test.2 (fun _ => 1 / 2)
  simp_rw [he, integral_neg] at h
  linarith

theorem repulsive_energy (j : Fin d) (x : Fin N → Cell d) :
    gibbsEnergy (repulsiveCosine j) x =
      -((∑ i, cos (x i j * (2 * π))) ^ 2 + (∑ i, sin (x i j * (2 * π))) ^ 2) / N := by
  unfold gibbsEnergy
  congr 1
  simp only [repulsiveCosine, Pi.neg_apply, cosinePotential, Pi.sub_apply, sub_mul, cos_sub,
    sum_neg_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sq]

theorem repulsive_kl_le (hN : 0 < N) (j : Fin d) :
    particleKL (torusVolume d) (gibbsDensity (N := N) (repulsiveCosine j)) (fun _ => 1) ≤
      ENNReal.ofReal (1 / N) := by
  have hE (x : Fin N → Cell d) : gibbsEnergy (repulsiveCosine j) x ≤ 0 := by
    rw [repulsive_energy]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  simpa [repulsiveCosine, cosinePotential] using
    (repulsive_pair j).entropy_bound (repulsive_mean j) hN hE

theorem repulsive_kl_pos (hN : 1 < N) (j : Fin d) :
    0 < particleKL (torusVolume d) (gibbsDensity (N := N) (repulsiveCosine j)) (fun _ => 1) := by
  let a : Cell d := fun _ => 1 / 4
  have hk : gibbsKernel (repulsiveCosine j) j a = -gibbsKernel (cosinePotential j) j a := by
    simp [gibbsKernel, cellPartial, repulsiveCosine, fderiv_neg]
  have h := repulsive_pair j
  apply (h.density N).strict_kl (h.nonzero hN ⟨0, zero_lt_one.trans hN⟩ j a ?_)
  rw [hk, cosine_force, show a j * (2 * π) = π / 2 by dsimp [a]; ring, sin_pi_div_two]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') one_ne_zero)

end JabinWang.Checks
