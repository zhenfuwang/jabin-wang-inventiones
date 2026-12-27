import JabinWang.PeriodicStability

/-!
# Preservation of a drift symmetry by solutions starting from the uniform law
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

theorem pairing_square (hp : JointPeriodicTest p) (hf : JointPeriodicTest φ)
    {C : ℝ} (hb : ∀ x, |φ x| ≤ C) :
    (∫ x, p x * φ x ∂base N d)^2 ≤ normSq p * C^2 := by
  have hi := ((hp.mul hf).pow 2).integral
  have hh := weighted_square (μ := base N d) (k := fun _ => 1)
    (g := fun x => p x * φ x) (integrable_const _) (by simpa using hi)
  simp only [one_mul,abs_one,integral_const, smul_eq_mul] at hh
  simp at hh
  unfold normSq
  rw [← integral_mul_const]
  refine hh.trans (integral_mono hi ((hp.pow 2).integral.mul_const (C^2)) (fun x => ?_))
  dsimp only
  rw [mul_pow]
  have hu := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  rw [sq_abs] at hu
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

variable (h : Equation ρ b σ T) (hσ : 0 < σ) (hr : 0 ≤ r) (hd : ∀ x, -r ≤ divergence b x)
  (h₀ : ρ 0 =ᵐ[base N d] fun _ => 1)

include h hσ hr hd h₀

theorem Equation.smoothed_invariant {z : Config N d} (hz : ∀ a, Function.Periodic (b a) z)
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => normSq (fun x => smoothed (bump N d n) ρ t (x+z) -
      smoothed (bump N d n) ρ t x)) atTop (𝓝 0) := by
  obtain ⟨hi,_,ha⟩ := initial_one h₀
  have he (n) : normSq (fun x => smoothed (bump N d n) ρ 0 (x+z) -
      smoothed (bump N d n) ρ 0 x) ≤ 0 := by simp [ha,normSq]
  refine tendsto_order.mpr ⟨fun c hc => Eventually.of_forall fun n =>
    hc.trans_le (normSq_nonneg _), fun ε hε => ?_⟩
  filter_upwards [h.translate_bound h hσ hr hd hi hi hz ht he _ (half_pos hε)] with n hn
  rw [mul_zero,zero_add] at hn
  exact hn.trans_lt (half_lt_self hε)

/-- Invariance is an identity for all smooth periodic observables,
including at the terminal trace. -/
theorem Equation.invariant {z : Config N d} (hz : ∀ a, Function.Periodic (b a) z)
    (ht : t ∈ Icc 0 T) (hf : JointPeriodicTest φ) :
    (∫ x, ρ t x * φ (x-z) ∂base N d) = ∫ x, ρ t x * φ x ∂base N d := by
  let u := fun n => smoothed (bump N d n) ρ t
  have hi := h.integrable ht
  have hu (n) : JointPeriodicTest (u n) := convolve_test (bump_test N d n) hi
  have hg : JointPeriodicTest (fun x => φ (x-z)) := by
    simpa only [sub_eq_add_neg] using hf.shift (-z)
  have hv := ((test_limit hi hg).sub (test_limit hi hf)).pow 2
  obtain ⟨C,hC⟩ := hf.2.2
  have hl := (h.smoothed_invariant hσ hr hd h₀ hz ht).mul_const (C^2)
  rw [zero_mul] at hl
  have he : ((∫ x, ρ t x * φ (x-z) ∂base N d) - ∫ x, ρ t x * φ x ∂base N d)^2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto' hv hl fun n => ?_
    change ((∫ x, u n x * φ (x-z) ∂base N d) - ∫ x, u n x * φ x ∂base N d)^2 ≤ _
    rw [← translate_pairing (hu n) hf, ← integral_sub
      (((hu n).shift z).mul hf).integral ((hu n).mul hf).integral]
    simp only [← sub_mul]
    exact pairing_square (((hu n).shift z).sub (hu n)) hf hC
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _)))

end PeriodicFlow

end JabinWang
