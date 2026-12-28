import JabinWang.GreenLowerOrder

/-!
# A uniform derivative estimate at half an order above the potential
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

def slope (u : Cell m → ℝ) (y : Cell m) : ℝ := ∑ i, |cellPartial i u y|

theorem slope_nonneg (u : Cell m → ℝ) (y : Cell m) : 0 ≤ slope u y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem partial_sq_bound (hδ : 0 < δ) (i : Fin m) (y : Cell m) :
    |cellPartial i (shifted δ) y| ≤ √(2 * k ^ 2) * (shifted δ y) ^ ((1:ℝ)/2) := by
  have he := (show cellPartial i (shifted δ) y ^ 2 ≤ squareGrad (shifted δ) y from
    Finset.single_le_sum (f := fun j => cellPartial j (shifted δ) y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    ((shifted_grad δ y).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hδ.le) (by positivity)))
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_mul (by positivity)]
  exact Real.abs_le_sqrt he

theorem slope_bound (hδ : 0 < δ) (s : ℝ) (y : Cell m) :
    slope (potential δ s) y ≤ (m * √(2 * k^2)) * barrier δ (s+1/2) y := by
  have hp (i : Fin m) : |cellPartial i (potential δ s) y| ≤
      √(2 * k^2) * barrier δ (s+1/2) y := by
    rw [potential_partial hδ,Pi.smul_apply,smul_eq_mul,neg_one_mul,abs_neg,abs_mul,
      abs_of_pos (barrier_pos hδ _ _)]
    refine (mul_le_mul_of_nonneg_left (partial_sq_bound hδ i y)
      (barrier_pos hδ _ _).le).trans_eq ?_
    rw [mul_left_comm,barrier,barrier,← rpow_add (shifted_pos hδ _)]
    ring_nf
  simpa only [slope,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)

theorem LowerOrder.slope_le (m : ℕ) (ht : t + 1/2 < s) :
    LowerOrder (m := m) s (fun δ => slope (potential δ t)) :=
  ((LowerOrder.power m ht).scale (by positivity : 0 ≤ (m * √(2 * k^2)))).mono
    fun _ hδ => slope_bound hδ.1 _

end Shear.Green

end

end JabinWang
