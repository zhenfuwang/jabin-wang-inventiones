import JabinWang.PeriodicEnergyBound
import JabinWang.PeriodicGronwall
import JabinWang.JointSquareDual
import JabinWang.YoungSquare

/-!
# The square integral of a weak solution with a divergence lower bound
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

open Real

theorem bump_contraction (hi : MemLp p 2 (base N d)) (n : ℕ) :
    normSq (convolve (bump N d n) p) ≤ normSq p := by
  have hf := bump_test N d n
  have hh := hi.integrable (by norm_num)
  have hj := hi.integrable_sq
  unfold normSq
  refine le_trans ?_ (integral_bump hj n).le
  refine integral_mono ((convolve_test hf hh).pow 2).integral (convolve_test hf hj).integral ?_
  intro x
  have ht (y : Config N d) : |bump N d n (x-y)| = bump N d n (x-y) :=
    abs_of_nonneg (bump_nonneg _ _)
  have he := weighted_square (g := p) (hf.reflect x).integral (by
    simp only [ht]
    exact ((hf.reflect x).weighted hj).congr (ae_of_all _ fun y => mul_comm _ _))
  simp_rw [ht,bump_mass,one_mul,mul_comm (bump N d n (x-_))] at he
  exact he

variable (h : Equation ρ b σ T)
  (hσ : 0 < σ) (hr : 0 ≤ r) (hd : ∀ x, -r ≤ divergence b x)

theorem flux_small (hb : ∀ a, JointPeriodicTest (b a)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a p, Integrable p (base N d) → (∀ y, 0 ≤ p y) → ∀ x,
      |current (bump N d n) p b a x - b a x * convolve (bump N d n) p x| ≤
        δ * convolve (bump N d n) p x :=
  eventually_all.mpr fun a => flux_error (hb a) hδ

include h hσ hr hd

theorem Equation.smoothed_normSq (hi : MemLp (ρ 0) 2 (base N d)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 T, normSq (smoothed (bump N d n) ρ t) ≤
      exp ((r+ε)*t) * normSq (ρ 0) := by
  obtain ⟨δ,hδ,hc⟩ := factor_small N d σ hε
  filter_upwards [flux_small h.smooth hδ] with n hn
  intro t ht
  have hf := bump_test N d n
  have hder (s) (hs : s ∈ Ioo 0 t) :
      slope (smoothed (bump N d n) ρ s) (speed (bump N d n) ρ b σ s) ≤
        (r+ε) * normSq (smoothed (bump N d n) ρ s) + 0 := by
    have hu : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hg := convolve_test hf (h.integrable hu)
    have he := forward_bound hσ h.smooth hd hg (current_test hf (h.integrable hu) h.smooth)
      hg (fun a => hn a _ (h.integrable hu) (h.nonneg _ hu))
    rw [add_zero,add_mul]
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (normSq_nonneg _)))
  have he := (h.path hf).estimate ht (add_nonneg hr hε.le) le_rfl hder
  rw [zero_mul, add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left (bump_contraction hi n) (exp_pos _).le)

/-- No upper bound on the divergence, and no spatial derivative of
the input law, occurs in the estimate. -/
theorem Equation.normSq_le (hi : MemLp (ρ 0) 2 (base N d)) (ht : t ∈ Icc 0 T) :
    MemLp (ρ t) 2 (base N d) ∧ normSq (ρ t) ≤ exp (r*t) * normSq (ρ 0) := by
  apply square_of_bump (h.measurable t ht) (h.integrable ht)
  intro ε hε
  have hc : Continuous (fun δ : ℝ => exp ((r+δ)*t) * normSq (ρ 0)) := by fun_prop
  have ha : ∀ᶠ δ in 𝓝[>] (0:ℝ), exp ((r+δ)*t) * normSq (ρ 0) <
      exp (r*t) * normSq (ρ 0) + ε :=
    hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by
      change exp ((r+0)*t) * normSq (ρ 0) < _
      rw [add_zero]
      exact lt_add_of_pos_right _ hε))
  obtain ⟨δ,hδ,he⟩ := (eventually_mem_nhdsWithin.and ha).exists
  filter_upwards [h.smoothed_normSq hσ hr hd hi hδ] with n hn
  exact (hn t ht).trans he.le

end PeriodicFlow

end JabinWang
