import JabinWang.EntropyBudgetSeries

/-!
# Entropy control for a sequence of exponential tests
-/

namespace JabinWang

open MeasureTheory Filter Real Set
open scoped ENNReal Topology

noncomputable section

namespace EntropyTests

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g p q : X → ℝ}
  {t a b ε : ℝ} {v : ℕ → X → ℝ}

def costPart (g : X → ℝ) (a : ℝ) (v : ℕ → X → ℝ) (n : ℕ) (x : X) :=
  share a n * (v n x * g x)

theorem Block.log_bound (h : Block μ g t p) (ht : 0 < t) (x : X) {Q : ℝ} (hQ : 0 < Q) :
    p x * log Q ≤ t * (p x * g x) + t * Q := by
  rcases (h.nonneg x).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul,mul_zero,zero_add]
    exact mul_nonneg ht.le hQ.le
  have hi := mul_le_entropy_exp he.le (log Q) (inv_pos.mpr ht)
  rw [log_inv,exp_log hQ,div_inv_eq_mul] at hi
  have hl := log_le_log he (h.upper x)
  rw [log_mul ht.ne' (exp_pos _).ne',log_exp] at hl
  linarith only [hi,he,mul_le_mul_of_nonneg_left hl he.le]

structure Series (μ : Measure X) (g : X → ℝ) (a : ℝ) (v : ℕ → X → ℝ) : Prop where
  positive : 0 < a
  small : a ≤ 1
  measurable : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  block : ∀ n, Block μ g (share a n) (v n)

namespace Series

variable (h : Series μ g a v)
include h

theorem share_one (n) : share a n ≤ 1 := (share_le h.positive n).trans h.small

theorem bound (n : ℕ) (x : X) : v n x ≤ share a n * exp (g x) :=
  ((h.block n).upper x).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_of_le_one_left (h.nonneg x) (h.share_one n)))
      (share_pos h.positive n).le)

theorem density : Budget μ v a :=
  ⟨h.positive,fun n => (h.block n).measurable,fun n => (h.block n).nonneg,
    fun x => ⟨_,(exp_pos _).le,fun n => h.bound n x⟩,fun n => (h.block n).integrable,
    fun n => (h.block n).mass⟩

theorem cost : Budget μ (costPart g a v) a := by
  refine ⟨h.positive,fun n => measurable_const.mul ((h.block n).measurable.mul h.measurable),
    fun n x => mul_nonneg (share_pos h.positive n).le
      (mul_nonneg ((h.block n).nonneg x) (h.nonneg x)),fun x => ?_,
    fun n => (h.block n).product.const_mul _,fun n => ?_⟩
  · refine ⟨exp (g x) * g x,mul_nonneg (exp_pos _).le (h.nonneg x),fun n =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (h.nonneg x))
        (share_pos h.positive n).le⟩
    exact (h.bound n x).trans (mul_le_of_le_one_left (exp_pos _).le (h.share_one n))
  unfold costPart
  rw [integral_const_mul,(h.block n).unit,mul_one]

theorem log_bound (x : X) {Q : ℝ} (hQ : 0 < Q) :
    total v x * log Q ≤ total (costPart g a v) x + a * Q := by
  refine le_of_tendsto' ((h.density.limit x).mul_const (log Q)) fun n => ?_
  change (∑ j ∈ Finset.range n, v j x) * log Q ≤ _
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun j _ =>
    (h.block j).log_bound (share_pos h.positive j) x hQ)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  exact add_le_add (h.cost.le n x) (mul_le_mul_of_nonneg_right (share_sum h.positive n) hQ.le)

end Series

end EntropyTests

end

end JabinWang
