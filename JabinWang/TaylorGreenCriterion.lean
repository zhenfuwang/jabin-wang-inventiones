import JabinWang.TaylorGreenInverse

/-!
# The exact viscosity criterion for convergence of Taylor–Green particle laws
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

/-- Relative entropy of the last joint law at the physical time T. -/
def terminalEntropy (q : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ) (σ T : ℝ) (N : ℕ) :=
  particleKL (torusVolume 2) (q N T) (density σ T)

def uniformEntropy (q : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ) (σ T : ℝ) (N : ℕ) :=
  intervalKL (q N) (density σ) T

variable (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) (hσ : 0 ≤ σ)
  (hq : ∀ N, 0 < N → ProductLaw (q N) e (density σ 0) circulation (ν N) T)

private theorem inverse_count_limit (b : ℝ) :
    Tendsto (fun n : ℕ => b / n) atTop (𝓝 0) := by
  simpa only [mul_one_div, mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul b

include hT in
theorem terminal_le_uniform (q : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ) (σ : ℝ) (N : ℕ) :
    terminalEntropy q σ T N ≤ uniformEntropy q σ T N :=
  particleKL_le_intervalKL (right_mem_Icc.mpr hT.le)

include hT hσ hq in
theorem uniform_entropy_estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ N, 0 < N →
      ProductEstimates (q N) (density σ) T C (quadraticScale N σ (ν N)) := by
  obtain ⟨L,_,h⟩ := quadratic_entropy e
  refine ⟨_,quadraticConstant_pos L hT,fun N hN => ?_⟩
  exact quadratic_estimates hT hσ hN (hq N hN)
    ((h T hT σ hσ (ν N) (hq N hN).positive N hN).2 _ (hq N hN))

include hT hσ hq in
theorem signal_limit (ht : Tendsto (terminalEntropy q σ T) atTop (𝓝 0)) :
    Tendsto (fun N => signal (ν N) T) atTop (𝓝 (signal σ T)) := by
  obtain ⟨A,hA,h⟩ := signal_estimate e hT hσ
  have hh : Tendsto (fun N => (terminalEntropy q σ T N).toReal) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hu : Tendsto (fun N => 4 * (A / N + (terminalEntropy q σ T N).toReal)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((inverse_count_limit A).add hh).const_mul 4
  have hs : Tendsto (fun N => (signal (ν N) T - signal σ T) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
      with n hn hf
    exact h n hn _ _ (hq _ hn) _ ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hf.ne).ge
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs.sqrt

include hT in
theorem signal_limit_viscosity (hs : Tendsto (fun N => signal (ν N) T) atTop (𝓝 (signal σ T))) :
    Tendsto ν atTop (𝓝 σ) := by
  have hk := k_pos
  have hp := signal_pos σ T
  have hl := hs.eventually (lt_mem_nhds (show signal σ T / 2 < signal σ T by linarith))
  have hh := tendsto_iff_dist_tendsto_zero.mp hs
  have hu : Tendsto (fun N => dist (signal (ν N) T) (signal σ T) /
      (signal σ T * k ^ 2 * T)) atTop (𝓝 0) := by
    simpa using hh.div_const (signal σ T * k ^ 2 * T)
  refine tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => dist_nonneg) ?_)
  filter_upwards [hl] with n hn
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (ν n), le_div_iff₀ (by positivity), mul_comm]
  exact signal_inverse hT hn.le

include hT hσ hq in
theorem convergence_criterion :
    (Tendsto (terminalEntropy q σ T) atTop (𝓝 0) ↔ Tendsto ν atTop (𝓝 σ)) ∧
    (Tendsto (uniformEntropy q σ T) atTop (𝓝 0) ↔ Tendsto ν atTop (𝓝 σ)) := by
  have forward (h : Tendsto ν atTop (𝓝 σ)) : Tendsto (uniformEntropy q σ T) atTop (𝓝 0) := by
    obtain ⟨C,_,hc⟩ := uniform_entropy_estimates e hT hσ hq
    exact (product_limits hc (quadraticScale_tendsto h)).1
  have lower (h : Tendsto (uniformEntropy q σ T) atTop (𝓝 0)) :
      Tendsto (terminalEntropy q σ T) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le _) (terminal_le_uniform hT q σ)
  have back (h : Tendsto (terminalEntropy q σ T) atTop (𝓝 0)) : Tendsto ν atTop (𝓝 σ) :=
    signal_limit_viscosity hT (signal_limit e hT hσ hq h)
  exact ⟨⟨back, fun h => lower (forward h)⟩,⟨fun h => back (lower h), forward⟩⟩

end

end TaylorGreen

end JabinWang
