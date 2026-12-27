import Checks.TwoModesBounds

/-!
# Recovering the observation scale from convergence
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

private theorem mul_min (x y C : ℝ) (hy : 1 ≤ y) (hC : 0 ≤ C) :
    C * min (y * x) 1 ≤ y * (C * min x 1) := by
  rw [mul_left_comm y C, mul_min_of_nonneg _ _ (zero_le_one.trans hy), mul_one]
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl hy) hC

theorem truncated_bounds (hT : 0 < T) (ha : 0 < a) (hb : a ≤ 1)
    (hw : CompactEntropySolution (particles a T N) w shearBasis
      (shearField singularProfile) 0 lineKernel 1 T) (hk : 0 < k) (hle : k ≤ N) :
    let cost := fun j : ℕ => ENNReal.ofReal (T * factor T * min (√((k:ℝ)^j * a^2)) 1)
    cost 1 ≤ marginalDerivativeError k w shearBasis reference T ∧
    cost 2 ≤ euclideanSobolevError k (particles a T N) w shearBasis reference T ∧
    cost 3 ≤ marginalSobolevError k (particles a T N) w shearBasis reference T := by
  obtain ⟨h1,h2,h3⟩ := gradient_bounds hT ha hb hw hk hle
  have hc := (mul_pos hT (factor_pos T)).le
  have hm : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs (j : ℕ) : √((k:ℝ)^j * a^2) = √((k:ℝ)^j) * a := by
    rw [sqrt_mul (by positivity), sqrt_sq ha.le]
  dsimp only
  refine ⟨?_, (ENNReal.ofReal_le_ofReal ?_).trans h2, (ENNReal.ofReal_le_ofReal ?_).trans h3⟩
  · rw [hs, pow_one]
    exact h1
  · rw [hs, sqrt_sq (Nat.cast_nonneg _)]
    simpa only [← mul_assoc (√k) (√k), mul_self_sqrt (Nat.cast_nonneg _)] using
      mul_min (√k * a) (√k) _ (one_le_sqrt.mpr hm) hc
  · rw [hs, pow_succ (k:ℝ) 2, sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _), mul_assoc (k:ℝ)]
    exact mul_min (√k * a) k _ hm hc

theorem tendsto_of_truncated {x : ℕ → ℝ} {f : ℕ → ℝ≥0∞} {C : ℝ} (hc : 0 < C)
    (hx : ∀ N, 0 ≤ x N)
    (hl : ∀ᶠ N in atTop, ENNReal.ofReal (C * min (√(x N)) 1) ≤ f N)
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Eventually.of_forall fun _ => zero_le _) hl
  have he : Tendsto (fun N => C * min (√(x N)) 1) atTop (𝓝 0) := by
    have hn (N : ℕ) : 0 ≤ C * min (√(x N)) 1 := by positivity
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hn _), ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hu : Tendsto (fun N => min (√(x N)) 1) atTop (𝓝 0) := by
    simpa only [mul_div_cancel_left₀ _ hc.ne', zero_div] using he.div_const C
  have hv : Tendsto (fun N => √(x N)) atTop (𝓝 0) := by
    refine hu.congr' ?_
    filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one)] with N hn
    exact min_eq_left ((min_lt_iff.mp hn).resolve_right (lt_irrefl _)).le
  simpa only [sq_sqrt (hx _), zero_pow (by decide : 2 ≠ 0)] using hv.pow 2

end JabinWang.Checks.TwoModes
