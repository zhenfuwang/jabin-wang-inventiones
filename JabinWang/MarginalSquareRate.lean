import JabinWang.MarginalSquare
import JabinWang.Pearson

/-!
# Marginal variation and entropy from second-order cancellation
-/

namespace JabinWang
open CoordinateProjection

open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {N k : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : (Fin N → X) → ℝ}

theorem variation_square {p : X → ℝ} (hi : MemLp p 2 μ) :
    (∫ x, ‖p x‖ ∂μ)^2 ≤ ∫ x, p x^2 ∂μ := by
  have h := weighted_square (k := fun _ => 1) (g := fun x => ‖p x‖)
    (integrable_const (μ := μ) _) (by simpa using hi.integrable_sq)
  simpa using h

theorem absoluteKL_le_square {p : X → ℝ} (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hm : ∫ x, p x ∂μ = 1) (hi : MemLp p 2 μ) :
    absoluteKL μ p ≤ ENNReal.ofReal (∫ x, (p x - 1)^2 ∂μ) := by
  have hb : Integrable (fun x => (p x - 1)^2 / 1) μ := by
    simpa only [div_one] using (hi.sub (memLp_const 1)).integrable_sq
  simpa [absoluteKL] using densityKL_le_pearson hp
    (r := fun _ => 1) (ae_of_all _ fun _ => zero_lt_one) hm (by simp) hb

theorem ExchangeableDensity.marginal_square_rate (hex : ExchangeableDensity μ f)
    (hf : Measurable f) (hi : MemLp f 2 (law μ N))
    (hm : (∫ x, f x ∂law μ N) = 1)
    (h₁ : ∀ b : Fin 1 ↪ Fin N, marginalDensity μ b f =ᵐ[law μ 1] fun _ => 1)
    (hN : 1 < N) (a : Fin k ↪ Fin N) {A : ℝ}
    (hb : (∫ x, (f x - 1)^2 ∂law μ N) ≤ A^2) :
    (∫ y, (marginalDensity μ a f y - 1)^2 ∂law μ k) ≤ (A * (k / N:ℝ))^2 := by
  let D := ∫ x, (f x - 1)^2 ∂law μ N
  have hd : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hkn : (k:ℝ) ≤ N := Nat.cast_le.mpr (by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding a)
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have he : (k:ℝ)*(k-1) ≤ N*((N:ℝ)-1)*(k/(N:ℝ))^2 := by
    have hp : 0 < (N:ℝ) := zero_lt_one.trans hn
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hkn (Nat.cast_nonneg k)]
  have ht := hex.marginal_chiSquare hf hi hm h₁ a
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < N*((N:ℝ)-1) from
    mul_pos (zero_lt_one.trans hn) (sub_pos.mpr hn))).mp
  refine ht.trans ((mul_le_mul_of_nonneg_right he hd).trans ?_)
  rw [mul_pow]
  calc
    _ ≤ (N:ℝ) * (N-1) * ((k:ℝ)/N)^2 * A^2 :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn.le)) (sq_nonneg _))
    _ = _ := by ring

/-- No constant in these inequalities depends on the label selection.
The input A bounds the L² norm of the centered joint density. -/
theorem ExchangeableDensity.marginal_rates (hex : ExchangeableDensity μ f)
    (hf : Measurable f) (hi : MemLp f 2 (law μ N))
    (hp : ∀ᵐ x ∂law μ N, 0 ≤ f x) (hm : (∫ x, f x ∂law μ N) = 1)
    (h₁ : ∀ b : Fin 1 ↪ Fin N, marginalDensity μ b f =ᵐ[law μ 1] fun _ => 1)
    (hN : 1 < N) (a : Fin k ↪ Fin N) {A : ℝ} (ha : 0 ≤ A)
    (hb : (∫ x, (f x - 1)^2 ∂law μ N) ≤ A^2) :
    let m := marginalDensity μ a f
    eLpNorm (m - fun _ => 1) 1 (law μ k) ≤ ENNReal.ofReal (A * (k / N:ℝ)) ∧
    absoluteKL (law μ k) m ≤ ENNReal.ofReal ((A * (k / N:ℝ))^2) := by
  intro m
  have h := hex.marginal_square_rate hf hi hm h₁ hN a hb
  have hj := marginal_memLp a hf hi
  have hd := hj.sub (memLp_const 1)
  refine ⟨?_,(absoluteKL_le_square (marginalDensity_nonneg a hp) (marginalDensity_mass a hm)
    hj).trans (ENNReal.ofReal_le_ofReal h)⟩
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (hd.integrable (by norm_num))]
  exact ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ((variation_square hd).trans h) (by positivity))

end JabinWang
