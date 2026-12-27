import JabinWang.PeriodicCentered

/-!
# Uniform estimates with a vanishing regularization error
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

open Real

theorem Path.limit_bound {u v : ℕ → ℝ → Config N d → ℝ} (h : ∀ n, Path (u n) (v n) T)
    (ht : t ∈ Icc 0 T) {A B D R : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hi : ∀ n, normSq (u n 0) ≤ D)
    (hd : ∀ η > 0, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 t,
      slope (u n s) (v n s) ≤ A * normSq (u n s) + (B + η*R)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, normSq (u n t) ≤ exp (A*t) * (D + B*t) + ε := by
  have hc : Continuous (fun η : ℝ => exp (A*t) * (D+(B+η*R)*t)) := by fun_prop
  have he : ∀ᶠ η in 𝓝[>] (0:ℝ), exp (A*t) * (D+(B+η*R)*t) < exp (A*t)*(D+B*t) + ε :=
    hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by
      change exp (A*t) * (D+(B+0*R)*t) < _
      rw [zero_mul,add_zero]
      exact lt_add_of_pos_right _ hε))
  obtain ⟨η,hη,hs⟩ := (eventually_mem_nhdsWithin.and he).exists
  filter_upwards [hd η hη] with n hn
  exact ((h n).estimate ht ha (add_nonneg hb (mul_nonneg (le_of_lt hη) hr)) hn).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (hi n) le_rfl) (exp_pos _).le).trans hs.le)

noncomputable def cap (p : Config N d → ℝ) (r T : ℝ) := exp ((r+1)*T) * normSq p

theorem cap_nonneg (p : Config N d → ℝ) (r T : ℝ) : 0 ≤ cap p r T :=
  mul_nonneg (exp_pos _).le (normSq_nonneg _)

theorem Equation.cap_bound (h : Equation ρ b σ T)
    (hσ : 0 < σ) (hr : 0 ≤ r) (hd : ∀ x, -r ≤ divergence b x)
    (hi : MemLp (ρ 0) 2 (base N d)) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 T,
      normSq (smoothed (bump N d n) ρ s) ≤ cap (ρ 0) r T := by
  filter_upwards [h.smoothed_normSq hσ hr hd hi one_pos] with n hn
  intro s hs
  exact (hn s hs).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))) (normSq_nonneg _))

theorem initial_one (h : ρ 0 =ᵐ[base N d] fun _ => 1) :
    MemLp (ρ 0) 2 (base N d) ∧ normSq (ρ 0) = 1 ∧
    ∀ n : ℕ, smoothed (bump N d n) ρ 0 = fun _ => 1 := by
  refine ⟨(memLp_const 1).ae_eq h.symm, ?_, fun n =>
    (convolve_congr _ h).trans (convolve_one n)⟩
  refine Eq.trans (integral_congr_ae (h.pow_const 2)) ?_
  simp

end PeriodicFlow

end JabinWang
