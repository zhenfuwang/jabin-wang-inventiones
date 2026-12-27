import JabinWang.InviscidClosedRates
import JabinWang.EmpiricalChaos

/-!
# Time-uniform rates and limits for exchangeable particle laws in any dimension
-/

namespace JabinWang.Inviscid

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d N : ℕ} {T σ τ M A C : ℝ} {r : ℝ → Cell d → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ}

/-- The constant multiplying the sum of sampling and viscosity errors. -/
def uniformConstant (M A T : ℝ) := Real.exp (M * A * T) * (1 + M * (1 + A * T))

theorem uniformConstant_pos (hM : 0 ≤ M) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    0 < uniformConstant M A T := by
  unfold uniformConstant
  positivity

def errorScale (N : ℕ) (σ τ : ℝ) : ℝ := 1 / N + |σ - τ|

theorem errorScale_nonneg (N : ℕ) (σ τ : ℝ) : 0 ≤ errorScale N σ τ := by
  unfold errorScale
  positivity

theorem linear_bound (hN : 0 < N) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) = 0) (hl : ClosedLinear ρ r M A σ τ T) :
    intervalKL ρ r T ≤ ENNReal.ofReal (uniformConstant M A T * errorScale N σ τ) := by
  apply iSup₂_le
  intro s hs
  have hs₀ := hs.1
  have hT := hs.1.trans hs.2
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : 1 / (N : ℝ≥0∞) = ENNReal.ofReal (1 / (N : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  have hr := hl s hs
  dsimp only at hr
  rw [h0, zero_add, he, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hr
  refine hr.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold uniformConstant
  rw [mul_assoc (Real.exp (M * A * T))]
  have hle : M * (1 + A * s) ≤ M * (1 + A * T) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hA)) hM
  have hscale : 1 / (N : ℝ) ≤ errorScale N σ τ := le_add_of_nonneg_right (abs_nonneg _)
  have habs : |σ - τ| ≤ errorScale N σ τ := le_add_of_nonneg_left (by positivity)
  refine mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hM hA))) ?_ (by positivity) (Real.exp_pos _).le
  rw [add_mul 1 (M * _), one_mul]
  exact add_le_add hscale (mul_le_mul hle habs (abs_nonneg _) (by positivity))

def riskConstant (C : ℝ) := 4 * (C + Real.log (Real.sqrt 2))

theorem riskConstant_nonneg (hC : 0 ≤ C) : 0 ≤ riskConstant C := by
  have hl := Real.log_nonneg (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))
  unfold riskConstant
  positivity

/-- All bounds are uniform in time, including the terminal law. -/
structure ProductEstimates (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (T C δ : ℝ) : Prop where
  entropy : intervalKL ρ r T ≤ ENNReal.ofReal (C * δ)
  marginal : ∀ m, 0 < m →
    intervalMarginalError m ρ r T ≤ ENNReal.ofReal (Real.sqrt (2 * m * C * δ))
  empirical : intervalEmpiricalRisk ρ r T ≤ ENNReal.ofReal (riskConstant C * δ)

theorem ProductEstimates.of_interval {δ : ℝ} (hN : 0 < N)
    (h : JointLimit ρ ρ T)
    (hsym : ∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume d) (ρ s))
    (hp : ∀ s ∈ Icc 0 T, ∀ x, 0 < r s x)
    (hr : ∀ s ∈ Icc 0 T, Measurable (r s))
    (hmass : ∀ s ∈ Icc 0 T, (∫ x, r s x ∂torusVolume d) = 1)
    (hC : 0 ≤ C) (hδ : 1 / (N : ℝ) ≤ δ)
    (hkl : intervalKL ρ r T ≤ ENNReal.ofReal (C * δ)) : ProductEstimates ρ r T C δ := by
  have hd := le_trans (by positivity : (0 : ℝ) ≤ 1 / N) hδ
  have hm (s : ℝ) : Measurable (ρ s) :=
    h.measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨hkl, fun m hm' => iSup₂_le fun s hs => ?_, iSup₂_le fun s hs => ?_⟩
  · have hb := (hsym s hs).marginalError_le hm' (ae_of_all _ (h.nonneg s))
      (h.mass s hs) (hm s) (hp s hs) (hr s hs) (hmass s hs)
    have ht := (particleKL_le_intervalKL (q := ρ) (v := r) hs).trans hkl
    refine hb.trans ((ENNReal.rpow_le_rpow
      (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2 : ℝ≥0∞) * m))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_)
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      mul_assoc (2 * (m : ℝ)), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num)]
    simp [ENNReal.ofReal_mul hC]
  have hb := empiricalRisk_le hN (ae_of_all _ (h.nonneg s)) (h.mass s hs)
    (hp s hs) (hr s hs) (hmass s hs)
  have hl := Real.log_nonneg (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))
  have hx : Real.log (Real.sqrt 2) / N ≤ Real.log (Real.sqrt 2) * δ := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hδ hl
  rw [riskConstant, mul_assoc, add_mul, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_ofNat]
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add
    ((particleKL_le_intervalKL hs).trans hkl) (ENNReal.ofReal_le_ofReal hx)) (zero_le _))

variable {p : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {δ ν : ℕ → ℝ}

theorem product_limits (h : ∀ N, 0 < N → ProductEstimates (p N) r T C (δ N))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun N => intervalKL (p N) r T) atTop (𝓝 0) ∧
    Tendsto (fun N => intervalEmpiricalRisk (p N) r T) atTop (𝓝 0) ∧
    ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
      Tendsto (fun N => (m N : ℝ) * δ N) atTop (𝓝 0) →
      Tendsto (fun N => intervalMarginalError (m N) (p N) r T) atTop (𝓝 0) := by
  have hb {f : ℕ → ℝ≥0∞} {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
      (hle : ∀ᶠ N in atTop, f N ≤ ENNReal.ofReal (g N)) : Tendsto f atTop (𝓝 0) := by
    have ht := ENNReal.tendsto_ofReal hg
    rw [ENNReal.ofReal_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le _) hle
  refine ⟨hb (g := fun N => C * δ N) ?_ ((eventually_gt_atTop 0).mono fun N hn =>
    (h N hn).entropy), hb (g := fun N => riskConstant C * δ N) ?_
    ((eventually_gt_atTop 0).mono fun N hn => (h N hn).empirical), fun m hm hl => ?_⟩
  · simpa only [mul_zero] using hδ.const_mul C
  · simpa only [mul_zero] using hδ.const_mul (riskConstant C)
  refine hb (g := fun N => Real.sqrt (2 * m N * C * δ N)) ?_ ?_
  · have he (N : ℕ) : 2 * m N * C * δ N = 2 * C * ((m N : ℝ) * δ N) := by ring
    simp_rw [he]
    simpa only [mul_zero, Real.sqrt_zero] using (hl.const_mul (2 * C)).sqrt
  filter_upwards [hm,eventually_gt_atTop 0] with n hmn hn
  exact (h n hn).marginal _ hmn

theorem errorScale_tendsto (hν : Tendsto ν atTop (𝓝 σ)) :
    Tendsto (fun N => errorScale N σ (ν N)) atTop (𝓝 0) := by
  simpa only [sub_self, abs_zero, add_zero] using
    tendsto_one_div_atTop_nhds_zero_nat.add (hν.const_sub σ).abs

end

end JabinWang.Inviscid
