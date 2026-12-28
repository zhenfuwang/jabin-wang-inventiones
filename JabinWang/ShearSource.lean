import JabinWang.ShearPotential

/-!
# The periodic Poisson source and its lower-order errors
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}
/-- Remainder in the square-gradient identity, vanishing to fourth
order at the pole. -/
def defect (y : Cell m) := ∑ j, (1 + cosine j y) ^ 2

theorem defect_nonneg (y : Cell m) : 0 ≤ defect y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem defect_le (y : Cell m) : defect y ≤ square y ^ 2 := by
  rw [sq]
  nth_rw 2 [square]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hn (i : Fin m) (_ : i ∈ Finset.univ) : 0 ≤ 1 + cosine i y := by
    linarith [(abs_le.mp (cosine_bound i y)).1]
  rw [sq]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum hn hj) (hn j hj)

theorem grad_identity (δ : ℝ) (y : Cell m) :
    squareGrad (shifted δ) y = k ^ 2 * (2 * square y - defect y) := by
  simp only [squareGrad,shifted_partial,square_partial,square,defect,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow,neg_sq]
  congr 1
  nlinarith [Waves.unit j y]

/-- At the critical exponent the second term becomes an approximate
point source. The other two errors are bounded by the potential. -/
def charge (δ s : ℝ) (y : Cell m) :=
  2 * (s + 1) * δ * barrier δ (s + 2) y

def source (δ s : ℝ) (y : Cell m) :=
  (m - 2 * (s + 1)) * barrier δ (s + 1) y + charge δ s y +
    (s + 1) * (barrier δ (s + 2) y * defect y) - barrier δ (s + 1) y * square y

theorem barrier_succ (hδ : 0 < δ) (s : ℝ) (y : Cell m) :
    barrier δ (s + 2) y * shifted δ y = barrier δ (s + 1) y := by
  simpa only [show s + 1 + 1 = s + 2 by ring] using barrier_step hδ (s + 1) y

theorem lap_source (hδ : 0 < δ) (s : ℝ) (y : Cell m) :
    -lap (barrier δ s) y = k ^ 2 * s * source δ s y := by
  rw [lap_barrier hδ,grad_identity]
  unfold source charge
  rw [← barrier_succ hδ]
  unfold shifted
  ring

theorem barrier_square (hδ : 0 < δ) (s : ℝ) (y : Cell m) :
    barrier δ (s + 1) y * square y ≤ barrier δ s y := by
  rw [← barrier_step hδ s]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ.le) (barrier_pos hδ _ _).le

theorem barrier_defect (hδ : 0 < δ) (s : ℝ) (y : Cell m) :
    barrier δ (s + 2) y * defect y ≤ barrier δ s y := by
  refine (mul_le_mul_of_nonneg_left (defect_le y) (barrier_pos hδ _ _).le).trans ?_
  rw [sq,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (square_nonneg _)) (barrier_square hδ s y)
  rw [← barrier_succ hδ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ.le) (barrier_pos hδ _ _).le

theorem charge_nonneg (hδ : 0 < δ) (hs : 0 ≤ s) (y : Cell m) :
    0 ≤ charge δ s y := by
  unfold charge
  have := barrier_pos hδ (s + 2) y
  positivity

theorem source_lower (hδ : 0 < δ) (hs : 0 ≤ s) (y : Cell m) :
    (m - 2 * (s + 1)) * barrier δ (s + 1) y + charge δ s y - barrier δ s y ≤
      source δ s y :=
  sub_le_sub (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (mul_nonneg (barrier_pos hδ _ _).le (defect_nonneg y)))) (barrier_square hδ s y)

theorem source_upper (hδ : 0 < δ) (hs : 0 ≤ s) (y : Cell m) :
    source δ s y ≤ (m - 2 * (s + 1)) * barrier δ (s + 1) y + charge δ s y +
      (s + 1) * barrier δ s y :=
  le_trans (sub_le_self _ (mul_nonneg (barrier_pos hδ _ _).le (square_nonneg _)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (barrier_defect hδ s y) (by positivity)))

end

end Shear

end JabinWang
