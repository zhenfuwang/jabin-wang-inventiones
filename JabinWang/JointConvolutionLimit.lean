import JabinWang.JointApproximation

/-!
# Testing a mollified joint density and passing back to the original law
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

theorem swap_bump (hi : Integrable p (base N d)) (hv : Integrable φ (base N d)) (n : ℕ) :
    (∫ x, convolve (bump N d n) p x * φ x ∂base N d) =
      ∫ y, p y * convolve (bump N d n) φ y ∂base N d := by
  have h := bump_test N d n
  obtain ⟨C,hC⟩ := h.2.2
  have hm : Measurable (fun z : Config N d × Config N d => bump N d n (z.1 - z.2)) :=
    h.1.continuous.measurable.comp (measurable_fst.sub measurable_snd)
  have ht : Integrable (fun z : Config N d × Config N d =>
      p z.2 * bump N d n (z.1 - z.2) * φ z.1) ((base N d).prod (base N d)) := by
    refine ((hv.mul_prod hi).bdd_mul hm.aestronglyMeasurable
      ⟨C,fun _ => (Real.norm_eq_abs _).trans_le (hC _)⟩).congr (ae_of_all _ fun z => ?_)
    dsimp only
    ring
  simp only [convolve, ← integral_mul_const, ← integral_const_mul]
  refine (integral_integral_swap ht).trans (integral_congr_ae (ae_of_all _ fun y =>
    integral_congr_ae (ae_of_all _ fun x => ?_)))
  dsimp only
  rw [← bump_even n (x-y), neg_sub]
  ring

theorem integral_bump (hi : Integrable p (base N d)) (n : ℕ) :
    (∫ x, convolve (bump N d n) p x ∂base N d) = ∫ x, p x ∂base N d := by
  simpa only [convolve_one, mul_one] using swap_bump hi (integrable_const 1) n

theorem test_limit (hi : Integrable p (base N d)) (hf : JointPeriodicTest φ) :
    Tendsto (fun n => ∫ x, convolve (bump N d n) p x * φ x ∂base N d)
      atTop (𝓝 (∫ x, p x * φ x ∂base N d)) := by
  simp_rw [swap_bump hi hf.integral]
  obtain ⟨C,hC⟩ := hf.2.2
  have ha (n) := convolve_test (bump_test N d n) hf.integral
  refine tendsto_integral_of_dominated_convergence (fun x => ‖p x‖ * C)
    (fun n => ((ha n).weighted hi).1) (hi.norm.mul_const _) ?_ ?_
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hb : convolve (bump N d n) φ x = ∫ y, bump N d n (x-y) * φ y ∂base N d :=
      integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    rw [hb]
    have hv := ((bump_test N d n).reflect x).integral
    refine (norm_integral_le_of_norm_le (hv.mul_const C) (ae_of_all _ fun y => ?_)).trans ?_
    · rw [norm_mul, Real.norm_of_nonneg (bump_nonneg _ _),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC _) (bump_nonneg _ _)
    rw [integral_mul_const,bump_mass,one_mul]
  · refine ae_of_all _ fun x => Tendsto.const_mul _ (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    filter_upwards [convolve_approx hf (half_pos hε)] with n hn
    exact (Real.dist_eq _ _).trans_lt ((hn x).trans_lt (half_lt_self hε))

end PeriodicFlow

end JabinWang
