import JabinWang.EntropyTailBlock

/-!
# Summing nonnegative tests with a geometric integral budget
-/

namespace JabinWang

open MeasureTheory Filter Real Set
open scoped ENNReal Topology

noncomputable section

namespace EntropyTests

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g p q : X → ℝ}
  {t a b ε : ℝ} {v : ℕ → X → ℝ}

def share (a : ℝ) (n : ℕ) := a * (1/2:ℝ)^n / 2

theorem share_pos (ha : 0 < a) (n : ℕ) : 0 < share a n := by unfold share; positivity

theorem share_le (ha : 0 < a) (n : ℕ) : share a n ≤ a := by
  have h := mul_le_of_le_one_right ha.le
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n))
  unfold share
  linarith

theorem share_sum (ha : 0 < a) (n : ℕ) : ∑ j ∈ Finset.range n, share a j ≤ a := by
  have he : (∑ j ∈ Finset.range n, share a j) + a * (1/2:ℝ)^n = a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,share,pow_succ]
      linarith
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ a * (1/2:ℝ)^n)).trans_eq he

def partialSum (v : ℕ → X → ℝ) (n : ℕ) (x : X) := ∑ j ∈ Finset.range n, v j x

def total (v : ℕ → X → ℝ) (x : X) := ⨆ n, partialSum v n x

structure Budget (μ : Measure X) (v : ℕ → X → ℝ) (a : ℝ) : Prop where
  positive : 0 < a
  measurable : ∀ n, Measurable (v n)
  nonneg : ∀ n x, 0 ≤ v n x
  bound : ∀ x, ∃ B, 0 ≤ B ∧ ∀ n, v n x ≤ share a n * B
  integrable : ∀ n, Integrable (v n) μ
  integral : ∀ n, (∫ x, v n x ∂μ) ≤ share a n

namespace Budget

variable (h : Budget μ v a)
include h

theorem partial_nonneg (n : ℕ) (x : X) : 0 ≤ partialSum v n x :=
  Finset.sum_nonneg fun _ _ => h.nonneg _ _

theorem increasing (x : X) : Monotone fun n => partialSum v n x :=
  monotone_nat_of_le_succ fun n => by
    unfold partialSum
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (h.nonneg _ _)

theorem bounded (x : X) : BddAbove (Set.range fun n => partialSum v n x) := by
  obtain ⟨B,hB,hb⟩ := h.bound x
  refine ⟨a*B,forall_mem_range.mpr fun n => ?_⟩
  refine (Finset.sum_le_sum (s := Finset.range n) (fun j _ => hb j)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (share_sum h.positive n) hB

theorem le (n : ℕ) (x : X) : partialSum v n x ≤ total v x := le_ciSup (h.bounded x) n

theorem total_nonneg (x : X) : 0 ≤ total v x := (h.partial_nonneg 0 x).trans (h.le 0 x)

theorem limit (x : X) : Tendsto (fun n => partialSum v n x) atTop (𝓝 (total v x)) :=
  tendsto_atTop_ciSup (h.increasing x) (h.bounded x)

theorem total_measurable : Measurable (total v) :=
  Measurable.iSup fun _ => Finset.measurable_fun_sum _ fun j _ => h.measurable j

theorem partial_integrable (n : ℕ) : Integrable (partialSum v n) μ :=
  integrable_finset_sum _ fun _ _ => h.integrable _

theorem partial_integral (n : ℕ) : (∫ x, partialSum v n x ∂μ) ≤ a := by
  unfold partialSum
  rw [integral_finset_sum _ fun _ _ => h.integrable _]
  exact (Finset.sum_le_sum fun j _ => h.integral j).trans (share_sum h.positive n)

theorem total_integral : Integrable (total v) μ ∧ (∫ x, total v x ∂μ) ≤ a :=
  fatou_bound h.partial_integrable (fun n => ae_of_all _ (h.partial_nonneg n))
    h.total_measurable (ae_of_all _ h.limit) h.partial_integral

end Budget

end EntropyTests

end

end JabinWang
