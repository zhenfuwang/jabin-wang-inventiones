import JabinWang.TaylorGreenMarginalCost

/-!
# An exact criterion for growing marginals and asymptotically maximal separation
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
theorem marginal_sufficient (hν : Tendsto (fun N => m N * (σ - ν N) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N => intervalMarginalError (m N) (q N) (density σ) T) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := uniform_entropy_estimates e hT hσ hq
  have hl := hm.add hν
  rw [zero_add] at hl
  have hu := ENNReal.tendsto_ofReal (hl.const_mul (2 * C)).sqrt
  rw [mul_zero,Real.sqrt_zero, ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hp,eventually_gt_atTop 0] with n hn hN
  refine ((hc n hN).marginal _ hn).trans_eq ?_
  unfold quadraticScale
  congr 2
  ring

include hT hσ hq hp hm in
/-- For sublinear marginal orders the weighted squared viscosity gap is
both necessary and sufficient, even if only the terminal laws are tested. -/
theorem marginal_criterion :
    (Tendsto (fun N => finalError (q N) (m N) σ T) atTop (𝓝 0) ↔
      Tendsto (fun N => m N * (σ - ν N) ^ 2) atTop (𝓝 0)) ∧
    (Tendsto (fun N => intervalMarginalError (m N) (q N) (density σ) T) atTop (𝓝 0) ↔
      Tendsto (fun N => m N * (σ - ν N) ^ 2) atTop (𝓝 0)) := by
  have lower (h : Tendsto (fun N => intervalMarginalError (m N) (q N) (density σ) T)
      atTop (𝓝 0)) : Tendsto (fun N => finalError (q N) (m N) σ T) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le _) (fun _ => finalError_le hT _ _ _)
  have h₁ := finalError_necessary e hT hσ hq hp hm
  have h₂ := marginal_sufficient e hT hσ hq hp hm
  exact ⟨⟨h₁,fun h => lower (h₂ h)⟩, ⟨fun h => h₁ (lower h),h₂⟩⟩

include hT hσ hq hp hm in
/-- Positive viscosities can approach the correct limit while the
growing marginal has asymptotically maximal L¹ error. -/
theorem maximal_separation (hν : Tendsto ν atTop (𝓝 σ))
    (hd : Tendsto (fun N => m N * (σ - ν N) ^ 2) atTop atTop) :
    Tendsto (fun N => finalError (q N) (m N) σ T) atTop (𝓝 2) ∧
    Tendsto (fun N => intervalMarginalError (m N) (q N) (density σ) T) atTop (𝓝 2) := by
  have hsig : Tendsto (fun n => signal (ν n) T) atTop (𝓝 (signal σ T)) := by
    have hc : Continuous (fun x => signal x T) := by unfold signal amplitude; fun_prop
    exact (hc.tendsto _).comp hν
  obtain ⟨B,hB,hb⟩ := viscosity_cost_bound hT hsig m
  have hc : Tendsto (fun n => signalCost (m n) σ (ν n) T) atTop atTop :=
    tendsto_atTop_mono' atTop hb (hd.const_mul_atTop hB)
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hc)
  have hl : Tendsto (fun N => ENNReal.ofReal (2 * (1 -
      Real.exp (-signalCost (m N) σ (ν N) T)))) atTop (𝓝 2) := by
    simpa only [Function.comp_def,sub_zero,mul_one,ENNReal.ofReal_ofNat]
      using ENNReal.tendsto_ofReal ((he.const_sub 1).const_mul 2)
  have hh := ENNReal.Tendsto.sub hl (matching_marginals e hT hq hp hm)
    (Or.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at hh
  have hu : ∀ᶠ N in atTop, intervalMarginalError (m N) (q N) (density σ) T ≤ 2 :=
    (eventually_gt_atTop 0).mono fun n hn => uniform_le_two e hσ hq n hn _
  have hf : Tendsto (fun N => finalError (q N) (m N) σ T) atTop (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_
      (hu.mono fun n hn => (finalError_le hT _ _ _).trans hn)
    filter_upwards [labels_available hm,eventually_gt_atTop 0] with n hn hn'
    exact tsub_le_iff_right.mpr (separated_labels e hT hσ hq n hn' _ hn)
  exact ⟨hf,tendsto_of_tendsto_of_tendsto_of_le_of_le' hf tendsto_const_nhds
    (Eventually.of_forall fun _ => finalError_le hT _ _ _) hu⟩

end

end TaylorGreen

end JabinWang
