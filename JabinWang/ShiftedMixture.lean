import JabinWang.ShiftedInitial

/-!
# A finite nonnegative combination of shifted entropies
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

/-- The index set can be empty. Addition of constraints will use the
disjoint union of their two finite index sets. -/
structure ShiftMix where
  I : Type
  finite : Fintype I
  R : I → ℝ
  shift : ∀ i, 1 ≤ R i
  c : I → ℝ
  pos : ∀ i, 0 ≤ c i

attribute [instance] ShiftMix.finite

namespace ShiftMix

variable (M : ShiftMix)

theorem positive (i : M.I) : 0 < M.R i := zero_lt_one.trans_le (M.shift i)

def cost (p : ℝ) := ∑ i, M.c i * shiftEntropy (M.R i) p
def slope (p : ℝ) := ∑ i, M.c i * shiftLog (M.R i) p
def pressure (p : ℝ) := ∑ i, M.c i * shiftPressure (M.R i) p
def curvature (p : ℝ) := ∑ i, M.c i * (1 / (M.R i + p))

theorem dual (p : ℝ) : p * M.slope p = M.cost p + M.pressure p := by
  simp only [slope,cost,pressure,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,shift_dual,mul_add]

theorem support (hp : 0 ≤ p) (hq : 0 ≤ q) :
    M.cost p + (q-p) * M.slope p ≤ M.cost q := by
  simp only [slope,cost,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (q-p) (M.c i),← mul_add]
  exact mul_le_mul_of_nonneg_left (shiftEntropy_support (M.positive i) hp hq) (M.pos i)

theorem cost_nonneg (hp : 0 ≤ p) : 0 ≤ M.cost p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (M.pos i) (shiftEntropy_nonneg (M.positive i) hp)

theorem slope_nonneg (hp : 0 ≤ p) : 0 ≤ M.slope p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (M.pos i) (shiftLog_nonneg (M.positive i) hp)

theorem curvature_nonneg (hp : 0 ≤ p) : 0 ≤ M.curvature p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (M.pos i)
    (one_div_nonneg.mpr (add_nonneg (M.positive i).le hp))

theorem slope_le (hp : 0 ≤ p) (hpq : p ≤ q) : M.slope p ≤ M.slope q :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub (log_le_log (add_pos_of_pos_of_nonneg (M.positive i) hp)
      (add_le_add le_rfl hpq)) le_rfl) (M.pos i)

theorem initial_integrable {N d : ℕ} (P : Initial N d) :
    Integrable (fun x => M.cost (P.p x)) (base N d) :=
  integrable_finset_sum _ fun i _ => (P.shifted_integrable (M.shift i)).const_mul (M.c i)

theorem integral_initial {N d : ℕ} (P : Initial N d) :
    (∫ x, M.cost (P.p x) ∂base N d) = ∑ i, M.c i * P.shifted (M.R i) := by
  unfold cost
  rw [integral_finset_sum _ (fun i _ => (P.shifted_integrable (M.shift i)).const_mul (M.c i))]
  simp only [integral_const_mul,Initial.shifted]

end ShiftMix

end

end Existence

end JabinWang
