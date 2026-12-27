import JabinWang.PeriodicRemainder

/-!
# Quadratic growth of the chi-squared divergence from uniform data
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

open Real

/-- A uniform initial law gains at most a quadratic square error at
small times. Only the negative part and the second moment of the
drift divergence enter the right hand side. -/
theorem Equation.centered (h : Equation ρ b σ T) (hσ : 0 < σ) (hr : 0 ≤ r)
    (hd : ∀ x, -r ≤ divergence b x) (h₀ : ρ 0 =ᵐ[base N d] fun _ => 1)
    (ht : t ∈ Icc 0 T) :
    MemLp (ρ t) 2 (base N d) ∧
      normSq (fun x => ρ t x - 1) ≤ exp (r*t+1) * t^2 * normSq (divergence b) := by
  obtain ⟨hi,_,ha⟩ := initial_one h₀
  rcases ht.1.eq_or_lt with hz|hp
  · subst t
    refine ⟨hi, le_of_eq ?_⟩
    simp only [normSq, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
    refine Eq.trans (integral_congr_ae ?_) (integral_zero _ _)
    filter_upwards [h₀] with x hx
    simp [hx]
  apply centered_square_of_bump (h.measurable t ht) (h.integrable ht)
  let u := fun n => smoothed (bump N d n) ρ
  let v := fun n => speed (bump N d n) ρ b σ
  let w := fun n s x => u n s x - 1
  have hw (n) : Path (w n) (v n) T := by
    simpa only [sub_zero] using (h.path (bump_test N d n)).sub (Path.one N d T)
  have hinit (n) : normSq (w n 0) ≤ 0 := by simp [w,u,ha,normSq]
  have ht' : exp (r*t+1) * t^2 * normSq (divergence b) =
      exp ((r+t⁻¹)*t) * (0 + t*normSq (divergence b) * t) := by
    rw [add_mul r,inv_mul_cancel₀ hp.ne']
    ring
  rw [ht']
  refine Path.limit_bound hw ht (by positivity) (mul_nonneg hp.le (normSq_nonneg _))
    (cap_nonneg (ρ 0) r T) hinit ?_
  intro η hη
  obtain ⟨δ,hδ,hc⟩ := factor_small N d σ hη
  filter_upwards [flux_small h.smooth hδ,h.cap_bound hσ hr hd hi] with n hn hm
  intro s hs
  have hu : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
  have hf := bump_test N d n
  have hj := h.integrable hu
  have he := centered_slope hσ h.smooth hd (convolve_test hf hj) (current_test hf hj h.smooth)
    (fun a => hn a _ hj (h.nonneg s hu)) hp
  exact he.trans (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul hc (hm s hu) (normSq_nonneg _) hη.le)))

theorem normSq_centered (hi : MemLp p 2 (base N d)) (hm : ∫ x, p x ∂base N d = 1) :
    normSq (fun x => p x - 1) = normSq p - 1 := by
  have hp := hi.integrable (by norm_num)
  have hg : Integrable (fun x => p x ^ 2 - 2 * p x) (base N d) :=
    hi.integrable_sq.sub (hp.const_mul 2)
  unfold normSq
  simp only [sub_sq,mul_one,one_pow]
  rw [integral_add hg (integrable_const _), integral_sub hi.integrable_sq (hp.const_mul _),
    integral_const_mul, hm]
  simp
  ring

/-- A common coefficient for the entire time interval, independent of
the particle count whenever r and the divergence moment bound D are. -/
noncomputable def envelope (r D T : ℝ) := √(exp (r*T+1) * max 1 D)

theorem envelope_pos (r D T : ℝ) : 0 < envelope r D T :=
  Real.sqrt_pos.mpr (mul_pos (exp_pos _) (lt_of_lt_of_le one_pos (le_max_left _ _)))

theorem Equation.uniform_bound (h : Equation ρ b σ T) (hσ : 0 < σ) (hr : 0 ≤ r)
    (hd : ∀ x, -r ≤ divergence b x) (h₀ : ρ 0 =ᵐ[base N d] fun _ => 1)
    {D : ℝ} (hD : normSq (divergence b) ≤ D) (ht : t ∈ Icc 0 T) :
    MemLp (ρ t) 2 (base N d) ∧
      normSq (fun x => ρ t x - 1) ≤ (envelope r D T * min t 1)^2 := by
  obtain ⟨hi,ha⟩ := h.centered hσ hr hd h₀ ht
  refine ⟨hi,?_⟩
  have he := mul_le_mul_of_nonneg_left ht.2 hr
  have hm : 1 ≤ max 1 D := le_max_left _ _
  rw [mul_pow,envelope,Real.sq_sqrt (mul_nonneg (exp_pos _).le (zero_le_one.trans hm))]
  rcases le_total t 1 with hle|hle
  · rw [min_eq_left hle,mul_right_comm (exp _) (max 1 D)]
    exact ha.trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (add_le_add he le_rfl)) (sq_nonneg _))
      (hD.trans (le_max_right _ _)) (normSq_nonneg _) (by positivity))
  rw [min_eq_right hle,one_pow,mul_one,normSq_centered hi (h.mass t ht)]
  obtain ⟨hi₀,hp,_⟩ := initial_one h₀
  have hb := (h.normSq_le hσ hr hd hi₀ ht).2
  rw [hp,mul_one] at hb
  exact (sub_le_self _ zero_le_one).trans (hb.trans ((exp_le_exp.mpr
    (he.trans (le_add_of_nonneg_right zero_le_one))).trans
      (le_mul_of_one_le_right (exp_pos _).le hm)))

end PeriodicFlow

end JabinWang
