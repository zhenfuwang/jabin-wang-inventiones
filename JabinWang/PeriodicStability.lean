import JabinWang.PeriodicDifference

/-!
# Square stability and uniqueness for weak solutions with smooth drift
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {τ : ℝ → Config N d → ℝ} {z : Config N d}
  {J L : Axis N d → Config N d → ℝ} {δ : ℝ}

variable (h : Equation ρ b σ T) (h' : Equation τ b σ T)
  (hσ : 0 < σ) (hr : 0 ≤ r) (hd : ∀ x, -r ≤ divergence b x)
  (hi : MemLp (ρ 0) 2 (base N d)) (hi' : MemLp (τ 0) 2 (base N d))

include h h' hσ hr hd hi hi'

open Real

/-- The laws may start from different initial data. A translation
of the first solution by a period of the drift is also allowed. -/
theorem Equation.translate_bound (hz : ∀ a, Function.Periodic (b a) z) (ht : t ∈ Icc 0 T)
    {D : ℝ} (h₀ : ∀ n : ℕ, normSq (fun x =>
      smoothed (bump N d n) ρ 0 (x+z) - smoothed (bump N d n) τ 0 x) ≤ D)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, normSq (fun x =>
      smoothed (bump N d n) ρ t (x+z) - smoothed (bump N d n) τ t x) ≤
      exp (r*t) * D + ε := by
  have hp (n) := ((h.path (bump_test N d n)).shift z).sub (h'.path (bump_test N d n))
  let R := 2 * (cap (ρ 0) r T + cap (τ 0) r T)
  have hR : 0 ≤ R := mul_nonneg (by norm_num) (add_nonneg (cap_nonneg _ _ _) (cap_nonneg _ _ _))
  have hc := Path.limit_bound hp ht hr (le_refl (0:ℝ)) hR h₀
  simp only [zero_mul,add_zero,zero_add] at hc
  refine hc ?_ ε hε
  intro η hη
  obtain ⟨δ,hδ,hc⟩ := factor_small N d σ hη
  filter_upwards [flux_small h.smooth hδ,h.cap_bound hσ hr hd hi,
    h'.cap_bound hσ hr hd hi'] with n hn hm hm'
  intro s hs
  have hu : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
  have hf := bump_test N d n
  have hj := h.integrable hu
  have hj' := h'.integrable hu
  have hh := slope_difference hσ h.smooth hd hz (convolve_test hf hj) (convolve_test hf hj')
    (current_test hf hj h.smooth) (current_test hf hj' h.smooth)
    (fun a => hn a _ hj (h.nonneg s hu)) (fun a => hn a _ hj' (h'.nonneg s hu))
  exact hh.trans (add_le_add le_rfl (mul_le_mul hc (mul_le_mul_of_nonneg_left
    (add_le_add (hm s hu) (hm' s hu)) (by norm_num))
      (mul_nonneg (by norm_num) (add_nonneg (normSq_nonneg _) (normSq_nonneg _))) hη.le))

theorem Equation.stability (ht : t ∈ Icc 0 T) :
    normSq (ρ t - τ t) ≤ exp (r*t) * normSq (ρ 0 - τ 0) := by
  have hi₀ := hi.integrable (by norm_num)
  have hi₀' := hi'.integrable (by norm_num)
  have he (n) : normSq (fun x => smoothed (bump N d n) ρ 0 (x+0) -
      smoothed (bump N d n) τ 0 x) ≤ normSq (ρ 0 - τ 0) := by
    simp only [smoothed,add_zero,← convolve_sub (bump_test N d n) hi₀ hi₀']
    exact bump_contraction (hi.sub hi') n
  have hh := h.translate_bound h' hσ hr hd hi hi' (z := 0)
    (fun _ x => by rw [add_zero]) ht he
  refine (square_of_bump (p := ρ t - τ t) ((h.measurable t ht).sub (h'.measurable t ht))
    ((h.integrable ht).sub (h'.integrable ht)) ?_).2
  intro ε hε
  filter_upwards [hh ε hε] with n hn
  rw [convolve_sub (bump_test N d n) (h.integrable ht) (h'.integrable ht)]
  simpa only [smoothed,add_zero,normSq] using hn

theorem Equation.unique (h₀ : ρ 0 =ᵐ[base N d] τ 0) (ht : t ∈ Icc 0 T) :
    ρ t =ᵐ[base N d] τ t := by
  have hl := h.stability h' hσ hr hd hi hi' ht
  have hz : normSq (ρ 0 - τ 0) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (integral_zero _ _)
    filter_upwards [h₀] with x hx
    simp [hx]
  rw [hz, mul_zero] at hl
  have hj := (h.normSq_le hσ hr hd hi ht).1.sub (h'.normSq_le hσ hr hd hi' ht).1
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hj.integrable_sq).mp
    (hl.antisymm (normSq_nonneg _))
  filter_upwards [he] with x hx
  simpa [sub_eq_zero] using hx

end PeriodicFlow

end JabinWang
