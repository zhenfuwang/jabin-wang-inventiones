import JabinWang.EnergyBudget
import JabinWang.WeakDistribution

/-!
# Pairing each dyadic level with a weak critical potential
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace EnergyTest

open Level

variable {d : ℕ} {φ k : Cell d → ℝ} {p q r a b A B C : ℝ}

def term (k φ : Cell d → ℝ) (a : ℝ) :=
  (above φ a).indicator (fun x => a ^ 2 * |k x|)

theorem term_nonneg (k φ : Cell d → ℝ) (a : ℝ) (x : Cell d) :
    0 ≤ term k φ a x := indicator_nonneg (fun _ _ => by positivity) x

theorem majorant (k φ : Cell d → ℝ) (x : Cell d) (ha : 0 < a) (n : ℕ)
    (hx : |φ x| ≤ scale a n) :
    |k x| * φ x ^ 2 ≤ a ^ 2 * |k x| + 4 * ∑ j ∈ range n, term k φ (scale a j) x := by
  induction n with
  | zero =>
    rw [scale_zero] at hx
    rw [range_zero,sum_empty,mul_zero,add_zero,mul_comm]
    exact mul_le_mul_of_nonneg_right ((sq_abs _).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) hx 2)) (abs_nonneg _)
  | succ n ih =>
    rw [sum_range_succ]
    by_cases he : |φ x| ≤ scale a n
    · exact (ih he).trans (by linarith [term_nonneg k φ (scale a n) x])
    have hz : x ∈ above φ (scale a n) := (not_le.mp he).le
    have hf : term k φ (scale a n) x = (scale a n)^2 * |k x| := indicator_of_mem hz _
    rw [hf,mul_add,← add_assoc]
    have hs := sum_nonneg (s := range n) fun j _ => term_nonneg k φ (scale a j) x
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [scale_succ] at hx
    have hk := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hx 2)
    exact (mul_le_mul_of_nonneg_left hk (abs_nonneg (k x))).trans_eq (by ring)

theorem term_integral (h : WeakTail (torusVolume d) r k B)
    (hp : Real.HolderConjugate r p) (hφ : PeriodicTest φ) (a : ℝ) :
    Integrable (term k φ a) (torusVolume d) ∧
      (∫ x, term k φ a x ∂torusVolume d) ≤ p * B * weight p φ a := by
  have hm := above_measurable hφ a
  refine ⟨((h.integrable hp.lt).abs.const_mul _).indicator hm,?_⟩
  rw [term,integral_indicator hm,integral_const_mul,weight]
  exact (mul_le_mul_of_nonneg_left (h.setIntegral_le hp _) (sq_nonneg a)).trans_eq (by ring)

theorem exists_scale (ha : 0 < a) (hφ : PeriodicTest φ) :
    ∃ n : ℕ, ∀ x, |φ x| ≤ scale a n := by
  obtain ⟨M,hM⟩ := hφ.bounded
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (M / a))).exists
  refine ⟨n,fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hM x).trans ((div_le_iff₀ ha).mp hn)

end EnergyTest

end

end JabinWang
