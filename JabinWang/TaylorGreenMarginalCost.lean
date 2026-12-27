import JabinWang.TaylorGreenMarginals

/-!
# Recovering a weighted viscosity gap from the product separation bound
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}


open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : ℕ → ℝ} {q : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ}

variable (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) (hσ : 0 ≤ σ)
  (hq : ∀ N, 0 < N → ProductLaw (q N) e (density σ 0) circulation (ν N) T)

variable {m : ℕ → ℕ} (hp : ∀ᶠ N in atTop, 0 < m N)
  (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0))

include hT hσ hq hp hm in
theorem signalCost_zero
    (ht : Tendsto (fun N => finalError (q N) (m N) σ T) atTop (𝓝 0)) :
    Tendsto (fun N => signalCost (m N) σ (ν N) T) atTop (𝓝 0) := by
  let c (N) := signalCost (m N) σ (ν N) T
  have hc (N) : 0 ≤ c N := signalCost_nonneg _ _ _ _
  have hl := ht.add (matching_marginals e hT hq hp hm)
  rw [zero_add] at hl
  have hb : Tendsto (fun n => ENNReal.ofReal (2 * (1 - Real.exp (-c n)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [labels_available hm, eventually_gt_atTop 0] with n hn hn'
    exact separated_labels e hT hσ hq n hn' _ hn
  have hpos (n) : 0 ≤ 2 * (1 - Real.exp (-c n)) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hc n))))
  have hr : Tendsto (fun n => 2 * (1 - Real.exp (-c n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hpos _), ENNReal.toReal_zero]
      using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb
  have he : Tendsto (fun n => Real.exp (-c n)) atTop (𝓝 1) := by
    have h' := (hr.div_const 2).const_sub 1
    have h₁ (n) : 1 - 2 * (1 - Real.exp (-c n)) / 2 = Real.exp (-c n) := by ring
    simpa only [h₁,zero_div,sub_zero] using h'
  simpa only [Real.log_exp,neg_neg,Real.log_one,neg_zero] using (he.log one_ne_zero).neg

include hp in
theorem signalCost_implies_signal
    (hl : Tendsto (fun N => signalCost (m N) σ (ν N) T) atTop (𝓝 0)) :
    Tendsto (fun N => signal (ν N) T) atTop (𝓝 (signal σ T)) := by
  have hu := hl.const_mul 8
  rw [mul_zero] at hu
  have hs : Tendsto (fun n => (signal (ν n) T - signal σ T) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hp] with n hn
    have hm' : (1 : ℝ) ≤ m n := by exact_mod_cast hn
    unfold signalCost
    rw [mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
    exact le_mul_of_one_le_left (sq_nonneg _) hm'
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs.sqrt

include hT in
theorem viscosity_cost_bound
    (hl : Tendsto (fun N => signal (ν N) T) atTop (𝓝 (signal σ T))) (m : ℕ → ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, B * (m N * (σ - ν N) ^ 2) ≤ signalCost (m N) σ (ν N) T := by
  have hk := k_pos
  have hs := signal_pos σ T
  let b := signal σ T * k ^ 2 * T
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b ^ 2 / 8, by positivity, ?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds (show signal σ T / 2 < signal σ T by linarith))]
    with n hn
  have h : b * |σ - ν n| ≤ |signal (ν n) T - signal σ T| := signal_inverse hT hn.le
  have hh := pow_le_pow_left₀ (mul_nonneg hb.le (abs_nonneg _)) h 2
  rw [mul_pow,sq_abs,sq_abs] at hh
  unfold signalCost
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (m n))]

include hT hσ hq hp hm in
theorem finalError_necessary
    (ht : Tendsto (fun N => finalError (q N) (m N) σ T) atTop (𝓝 0)) :
    Tendsto (fun N => m N * (σ - ν N) ^ 2) atTop (𝓝 0) := by
  have hl := signalCost_zero e hT hσ hq hp hm ht
  obtain ⟨B,hB,hb⟩ := viscosity_cost_bound hT (signalCost_implies_signal hp hl) m
  have hu := hl.div_const B
  rw [zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hb] with n hn
  rw [le_div_iff₀ hB,mul_comm]
  exact hn

end

end TaylorGreen

end JabinWang
