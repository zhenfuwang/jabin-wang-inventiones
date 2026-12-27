import JabinWang.SymmetricPairEstimate
import JabinWang.TorusLaw

/-!
# The pair observables in (44) and (45)

For a bounded velocity the score itself controls the observable.
For an odd velocity with an inverse-distance singularity the
symmetrized observable contains a score difference instead. The
pair sum always includes the diagonal. A zero diagonal convention
for the velocity and divergence removes the original self-interaction.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset Real

variable {N d : ℕ} {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
  {s : Fin d → Cell d → ℝ} {A B L : ℝ}

structure OddVelocity (K : Fin d → Cell d → ℝ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  odd : ∀ i u, K i (-u) = -K i u
  size : ∀ i u, |K i u| * ‖torusPoint u‖ ≤ A

theorem OddVelocity.zero (h : OddVelocity K A) (j : Fin d) : K j 0 = 0 := by
  have he := h.odd j 0
  rw [neg_zero] at he
  linarith

noncomputable def pairField (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ)
    (s : Fin d → Cell d → ℝ) (x z : Cell d) : ℝ :=
  (∑ j, K j (x - z) * s j x) + D (x - z)

theorem pairField_measurable (hk : ∀ j, Measurable (K j)) (hd : Measurable D)
    (hs : ∀ j, Measurable (s j)) : Measurable (Function.uncurry (pairField K D s)) := by
  unfold Function.uncurry pairField
  fun_prop

theorem pairField_self (hK : ∀ j, K j 0 = 0) (hD : D 0 = 0) (x : Cell d) :
    pairField K D s x x = 0 := by simp [pairField, hK, hD]

theorem pairField_bound (hk : ∀ j u, |K j u| ≤ A) (hd : ∀ u, |D u| ≤ L)
    (s : Fin d → Cell d → ℝ) (x z : Cell d) :
    |pairField K D s x z| ≤ A * (∑ j, |s j x|) + L := by
  rw [pairField, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hd _))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hk _ _) (abs_nonneg _)

theorem OddVelocity.sym_eq (h : OddVelocity K A) (D : Cell d → ℝ)
    (s : Fin d → Cell d → ℝ) (x z : Cell d) :
    symPair (pairField K D s) x z =
      ((∑ j, K j (x - z) * (s j x - s j z)) + D (x - z) + D (z - x)) / 2 := by
  have he (j) : K j (z - x) = -K j (x - z) := by
    rw [← h.odd, neg_sub]
  simp only [symPair, pairField, he, mul_sub, neg_mul, sum_neg_distrib, sum_sub_distrib]
  ring

theorem OddVelocity.sym_bound (h : OddVelocity K A) (hd : ∀ u, |D u| ≤ L)
    {x : Cell d} (hB : 0 ≤ B)
    (hs : ∀ z j, |s j x - s j z| ≤ B * ‖torusPoint (x - z)‖) (z : Cell d) :
    |symPair (pairField K D s) x z| ≤ (d : ℝ) * A * B + L := by
  have hv (j : Fin d) :
      |K j (x - z) * (s j x - s j z)| ≤ A * B := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hs z j) (abs_nonneg _)).trans ?_
    rw [mul_comm B, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.size _ _) hB
  have hu : |∑ j, K j (x - z) * (s j x - s j z)| ≤ (d : ℝ) * A * B := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hv j).trans_eq ?_)
    simp [mul_assoc]
  rw [h.sym_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hn := h.nonneg
  refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hu (hd _)))
    (hd _) |>.trans ?_)
  linarith [show 0 ≤ (d : ℝ) * A * B by positivity]

end JabinWang.Inviscid
