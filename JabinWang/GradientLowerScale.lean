import JabinWang.GradientScaling

/-!
# Convergence criteria from truncated gradient bounds
-/

namespace JabinWang
open Real Filter
open scoped ENNReal Topology

private theorem mul_min (x y C : ℝ) (hy : 1 ≤ y) (hC : 0 ≤ C) :
    C * min (y * x) 1 ≤ y * (C * min x 1) := by
  rw [mul_left_comm y C, mul_min_of_nonneg _ _ (zero_le_one.trans hy), mul_one]
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl hy) hC

/-- Extract the three power scales from a common lower bound on
each coordinate and its Euclidean and summed versions. -/
theorem gradient_lower_scale {k : ℕ} {a C : ℝ} {X Y Z : ℝ≥0∞}
    (hc : 0 ≤ C) (ha : 0 ≤ a) (hk : 0 < k)
    (h : let L := C * min (√k * a) 1
         ENNReal.ofReal L ≤ X ∧ ENNReal.ofReal (√k * L) ≤ Y ∧ ENNReal.ofReal (k * L) ≤ Z) :
    let cost := fun j : ℕ => ENNReal.ofReal (C * min (√((k:ℝ)^j * a^2)) 1)
    cost 1 ≤ X ∧ cost 2 ≤ Y ∧ cost 3 ≤ Z := by
  obtain ⟨h1,h2,h3⟩ := h
  have hm : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs (j : ℕ) : √((k:ℝ)^j * a^2) = √((k:ℝ)^j) * a := by
    rw [sqrt_mul (by positivity), sqrt_sq ha]
  dsimp only
  refine ⟨?_, (ENNReal.ofReal_le_ofReal ?_).trans h2, (ENNReal.ofReal_le_ofReal ?_).trans h3⟩
  · rw [hs, pow_one]
    exact h1
  · rw [hs, sqrt_sq (Nat.cast_nonneg _)]
    simpa only [← mul_assoc (√k) (√k), mul_self_sqrt (Nat.cast_nonneg _)] using
      mul_min (√k * a) (√k) _ (one_le_sqrt.mpr hm) hc
  · rw [hs, pow_succ (k:ℝ) 2, sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _), mul_assoc (k:ℝ)]
    exact mul_min (√k * a) k _ hm hc

/-- Truncation at one does not change convergence to zero. -/
theorem tendsto_of_truncated_sqrt {x : ℕ → ℝ} {f : ℕ → ℝ≥0∞} {C : ℝ} (hc : 0 < C)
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

/-- A positive truncated lower bound and a square-root upper bound
characterize convergence without a smallness assumption on x. -/
theorem tendsto_iff_truncated_sqrt {x : ℕ → ℝ} {f : ℕ → ℝ≥0∞} {C D : ℝ} (hc : 0 < C)
    (hx : ∀ N, 0 ≤ x N)
    (hl : ∀ᶠ N in atTop, ENNReal.ofReal (C * min (√(x N)) 1) ≤ f N)
    (hu : ∀ᶠ N in atTop, f N ≤ ENNReal.ofReal (D * √(x N))) :
    Tendsto f atTop (𝓝 0) ↔ Tendsto x atTop (𝓝 0) := by
  refine ⟨tendsto_of_truncated_sqrt hc hx hl, fun h => ?_⟩
  have ht := ENNReal.tendsto_ofReal (h.sqrt.const_mul D)
  rw [sqrt_zero, mul_zero, ENNReal.ofReal_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le _) hu

end JabinWang
