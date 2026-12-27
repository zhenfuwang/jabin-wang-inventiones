import JabinWang.TaylorGreenCriterion

/-!
# Sharp rates for the joint particle and viscosity limit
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

/-- An eventual order bound that allows an extended-valued entropy. -/
def EntropyRate (H : ℕ → ℝ≥0∞) (δ : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, H N ≤ ENNReal.ofReal (C * δ N)

/-- The squared viscosity gap sets the scale for entropy. -/
def ViscosityRate (ν : ℕ → ℝ) (σ : ℝ) (δ : ℕ → ℝ) :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N in atTop, (σ - ν N) ^ 2 ≤ D * δ N

variable {δ : ℕ → ℝ}

theorem EntropyRate.tendsto {H : ℕ → ℝ≥0∞} (h : EntropyRate H δ)
    (hl : Tendsto δ atTop (𝓝 0)) : Tendsto H atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h
  have hu := ENNReal.tendsto_ofReal (hl.const_mul C)
  rw [mul_zero, ENNReal.ofReal_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) hc

include hT hσ hq in
theorem terminal_necessity (hd : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) ≤ δ N)
    (hl : Tendsto δ atTop (𝓝 0)) (h : EntropyRate (terminalEntropy q σ T) δ) :
    ViscosityRate ν σ δ := by
  have hs := signal_limit e hT hσ hq (h.tendsto hl)
  have hp := signal_pos σ T
  have hu := hs.eventually (lt_mem_nhds (show signal σ T / 2 < signal σ T by linarith))
  have hk := k_pos
  let B := signal σ T * k ^ 2 * T
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨A,hA,ha⟩ := signal_estimate e hT hσ
  refine ⟨4 * (A + C) / B ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,hd,hc,hu] with n hn hd' hcn hun
  have hd₀ := le_trans (by positivity : (0 : ℝ) ≤ 1 / n) hd'
  have h₁ := ha n hn _ _ (hq _ hn) _ (mul_nonneg hC hd₀) hcn
  have h₂ : B * |σ - ν n| ≤ |signal (ν n) T - signal σ T| := signal_inverse hT hun.le
  have h₃ := pow_le_pow_left₀ (mul_nonneg hB.le (abs_nonneg _)) h₂ 2
  rw [mul_pow, sq_abs, sq_abs] at h₃
  have h₄ : A / n ≤ A * δ n := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hd' hA
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hB 2), mul_comm]
  exact (h₃.trans h₁).trans (by linarith)

include hT hσ hq in
theorem uniform_sufficiency (hd : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) ≤ δ N)
    (h : ViscosityRate ν σ δ) : EntropyRate (uniformEntropy q σ T) δ := by
  obtain ⟨C,hC,hc⟩ := uniform_entropy_estimates e hT hσ hq
  obtain ⟨D,hD,hh⟩ := h
  refine ⟨C * (1 + D), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,hd,hh] with n hn hd' hh'
  refine (hc n hn).entropy.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hd' hh') hC.le

include hT hσ hq in
/-- For every vanishing scale at least as large as sampling error,
even the final entropy has the stated rate exactly when the viscosity
gap squared does. This also characterizes the uniform-in-time rate. -/
theorem rate_criterion (hd : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) ≤ δ N) (hl : Tendsto δ atTop (𝓝 0)) :
    (EntropyRate (terminalEntropy q σ T) δ ↔ ViscosityRate ν σ δ) ∧
    (EntropyRate (uniformEntropy q σ T) δ ↔ ViscosityRate ν σ δ) := by
  have lower (h : EntropyRate (uniformEntropy q σ T) δ) :
      EntropyRate (terminalEntropy q σ T) δ := by
    obtain ⟨C,hC,hc⟩ := h
    exact ⟨C,hC,hc.mono fun N hn => (terminal_le_uniform hT q σ N).trans hn⟩
  have back := terminal_necessity e hT hσ hq hd hl
  have forward := uniform_sufficiency e hT hσ hq hd
  exact ⟨⟨back, fun h => lower (forward h)⟩,⟨fun h => back (lower h),forward⟩⟩

include hT hσ hq in
theorem inverse_count_iff :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, uniformEntropy q σ T N ≤ ENNReal.ofReal (C / N)) ↔
    (∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N in atTop, (σ - ν N) ^ 2 ≤ D / N) := by
  simpa only [EntropyRate,ViscosityRate,mul_one_div] using
    (rate_criterion e hT hσ hq (δ := fun N => 1 / N) (Eventually.of_forall fun _ => le_rfl)
      tendsto_one_div_atTop_nhds_zero_nat).2

end

end TaylorGreen

end JabinWang
