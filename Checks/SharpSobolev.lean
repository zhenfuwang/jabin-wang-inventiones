import Checks.SharpGradientRate

/-!
# The exact order threshold for the summed derivative error

The slopes of the two bounds depend only on the time horizon. The
entropy solutions exist for all particle counts and the criterion is
independent of how their distributional derivatives are represented.
-/

namespace JabinWang.Checks.SharpHeat
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {t : ℝ} {m : ℕ → ℕ}
  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem sobolev_order_iff (ht : 0 < t) (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N)
    (hw : ∀ N, 0 < N → CompactEntropySolution (particles t N) (w N) shearBasis
      (shearField singularProfile) 0 lineKernel 1 t) :
    Tendsto (fun N => marginalSobolevError (m N) (particles t N) (w N) shearBasis
      (fun _ _ => 1) t) atTop (𝓝 0) ↔
      Tendsto (fun N => (m N : ℝ) ^ 2 / N) atTop (𝓝 0) := by
  constructor
  · intro hv
    have h : Tendsto (fun N => ENNReal.ofReal (slope t * ((m N : ℝ) / √N))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
        (Eventually.of_forall fun _ => zero_le _) ?_
      filter_upwards [hm] with N hn
      exact (gradient_bounds ht (hw N (hn.1.trans_le hn.2)) hn.1 hn.2).2.2.1
    have hs := slope_pos ht
    have hu : Tendsto (fun N => slope t * ((m N : ℝ) / √N)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (by positivity : 0 ≤
        slope t * ((m _ : ℝ) / √(_ : ℕ))), ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    have he (N : ℕ) : (slope t * ((m N : ℝ) / √N) / slope t) ^ 2 = (m N : ℝ) ^ 2 / N := by
      rw [mul_div_cancel_left₀ _ hs.ne', div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simpa only [he, zero_div, zero_pow (by decide : 2 ≠ 0)] using (hu.div_const (slope t)).pow 2
  · apply tendsto_of_uniform_sobolev_rate (B := t * (1 / 2) + √t * √(budget t))
    filter_upwards [hm] with N hn
    exact (gradient_bounds ht (hw N (hn.1.trans_le hn.2)) hn.1 hn.2).2.2.2

theorem sobolev_example (ht : 0 < t) :
    ∃ w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2),
      (∀ N, 0 < N → CompactEntropySolution (particles t N) (w N) shearBasis
        (shearField singularProfile) 0 lineKernel 1 t) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) →
        (Tendsto (fun N => marginalSobolevError (m N) (particles t N) (w N) shearBasis
          (fun _ _ => 1) t) atTop (𝓝 0) ↔
        Tendsto (fun N => (m N : ℝ) ^ 2 / N) atTop (𝓝 0)) := by
  have h (N : ℕ) : ∃ w, 0 < N → CompactEntropySolution (particles t N) w shearBasis
      (shearField singularProfile) 0 lineKernel 1 t := by
    by_cases hn : 0 < N
    · obtain ⟨v, hv⟩ := solution ht N hn
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun hn' => (hn hn').elim⟩
  choose w hw using h
  exact ⟨w, hw, fun _ hm => sobolev_order_iff ht hm hw⟩

end JabinWang.Checks.SharpHeat
