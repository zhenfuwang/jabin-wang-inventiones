import JabinWang.EnergyHighBound

/-!
# Localizing a quadratic pairing to the large values of a test
-/

namespace JabinWang

open MeasureTheory Set Filter Real Finset EnergyTest
open scoped ENNReal Topology ContDiff

noncomputable section

variable {d : ℕ} {φ k g : Cell d → ℝ} {a b A B C ε δ : ℝ}

namespace EnergyTest

open Level

theorem split_high (hi : Integrable g (torusVolume d)) (hj : Integrable k (torusVolume d))
    (he : ∀ᵐ x ∂torusVolume d, |g x| ≤ |k x|) (hφ : PeriodicTest φ) (ha : 0 < a) :
    (∫ x, |g x| * φ x ^ 2 ∂torusVolume d) ≤
      (∫ x, |k x| * high a (φ x) ^ 2 ∂torusVolume d) +
        4 * a ^ 2 * (∫ x, |g x| ∂torusVolume d) := by
  have hu : Integrable (fun x => |k x| * high a (φ x) ^ 2) (torusVolume d) :=
    (square_test (high_test hφ a)).integrable_mul_right hj.abs
  rw [← integral_const_mul,← integral_add hu (hi.abs.const_mul _)]
  refine integral_mono_ae ((square_test hφ).integrable_mul_right hi.abs)
    (hu.add (hi.abs.const_mul _)) ?_
  filter_upwards [he] with x hx
  rcases le_total (2*a) |φ x| with hh|hh
  · rw [high_large ha hh]
    exact (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_comm]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow] at hs
  norm_num at hs
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

theorem small_high (hd : 1 < d) (h : InfinitesimalForm k) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : Cell d → ℝ, PeriodicTest φ → ∀ a : ℝ, 0 < a →
      cost φ ≤ δ * a ^ 2 →
      (∫ x, |k x| * high a (φ x) ^ 2 ∂torusVolume d) ≤ ε * cost φ := by
  obtain ⟨C,hC,hb⟩ := step_bounded
  have hm : 0 < (1 + 2 * C)^2 := by positivity
  obtain ⟨B,hB,ht⟩ := h.test (ε/2 / (1 + 2*C)^2) (by positivity)
  obtain ⟨δ,hδ,he⟩ := high_square hd (by positivity : 0 < ε/2 / (B+1))
  refine ⟨δ,hδ,fun φ hφ a ha hh => (ht _ (high_test hφ a)).trans ?_⟩
  calc
    _ ≤ ε/2 / (1 + 2*C)^2 * ((1 + 2*C)^2 * cost φ) +
        (B+1) * (ε/2 / (B+1) * cost φ) :=
      add_le_add (mul_le_mul_of_nonneg_left (high_cost hφ ha hC hb) (by positivity))
        (mul_le_mul (le_add_of_nonneg_right zero_le_one) (he φ hφ a ha hh)
          (integral_nonneg fun _ => sq_nonneg _) (by positivity))
    _ = ε * cost φ := by
      rw [← mul_assoc,div_mul_cancel₀ _ hm.ne',← mul_assoc,mul_div_cancel₀ _
        (by positivity : B+1 ≠ 0),← add_mul,add_halves]

end EnergyTest

end

end JabinWang
