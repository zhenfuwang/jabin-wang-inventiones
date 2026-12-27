import Checks.DiffusionMoving
import Checks.DiffusionSlice

/-!
# Detecting the diffusivity error at every fixed positive time
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}

variable {m : ℕ → ℕ} {u v t ν : ℕ → ℝ}

theorem fixed_lower (hσ : 0 ≤ σ) (hs : 0 < s) (hk : 0 < k) :
    gap (σ+1) s / 16 * min (√k * |σ-τ|) 1 ≤
      min (√k * |heatAmplitude τ s - heatAmplitude σ s|) 1 / 16 := by
  have ht := right_mem_Icc.mpr (half_le_self hs.le)
  have hg := gap_pos (σ+1) hs
  have hb := mul_le_of_le_one_right hg.le (min_le_right (√k * |σ-τ|) 1)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
  refine le_min ?_ (by linarith only [hb, show gap (σ+1) s ≤ 1 from min_le_right _ _])
  rcases le_total τ (σ+1) with he|he
  · have hd := mul_le_mul_of_nonneg_left
      (gap_le (σ := σ) hs (show 0 < σ+1 by linarith) (by linarith) he ht) (sqrt_nonneg k)
    have hm := mul_le_mul_of_nonneg_left (min_le_left (√k * |σ-τ|) 1) hg.le
    linarith only [hd,hm]
  · have hr : 1 ≤ √k := one_le_sqrt.mpr (by exact_mod_cast hk)
    have hd := (large_gap hs hσ le_rfl he ht).trans (le_mul_of_one_le_left (abs_nonneg _) hr)
    linarith only [hb,hd]

theorem fixed_upper (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hT : 0 < T)
    (hk : 0 < k) (hle : k ≤ N) :
    intervalMarginalError k (heatParticles N τ T) (heatProfile σ) T ≤
      ENNReal.ofReal (3 * (2 * π)^2 * T * √((k:ℝ) * (σ-τ)^2)) := by
  refine (interval_bounds hT hσ hτ hk hle).2.2.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq_eq_abs]
  have hu := mul_le_mul_of_nonneg_left (window_mem hT.le hσ hτ).2
    (show 0 ≤ √k * (2 * π)^2 * |σ-τ| by positivity)
  have hb := min_le_left (√k * scale σ τ T) 1
  unfold scale at *
  linarith only [hu,hb]

/-- At a fixed horizon, even one prescribed positive time detects
exactly the same convergence threshold as the whole interval. -/
theorem density_iff (hs : s ∈ Ioc 0 T) (hσ : 0 ≤ σ)
    (hν : ∀ᶠ N in atTop, 0 ≤ ν N)
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    let S := fun N => marginalError (torusVolume 2) (m N)
      (heatParticles N (ν N) T s) (heatProfile σ s)
    let E := fun N => essentialMarginalError (m N) (heatParticles N (ν N) T) (heatProfile σ) T
    let I := fun N => intervalMarginalError (m N) (heatParticles N (ν N) T) (heatProfile σ) T
    let R := fun N => (m N : ℝ) * (σ - ν N)^2
    (Tendsto S atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) ∧
    (Tendsto E atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) ∧
    (Tendsto I atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) := by
  intro S E I R
  have hT := hs.1.trans_le hs.2
  have ht := Ioc_subset_Icc_self hs
  let C := gap (σ+1) s / 16
  have hc : 0 < C := div_pos (gap_pos (σ+1) hs.1) (by norm_num)
  have hx (N) : 0 ≤ R N := by unfold R; positivity
  have hb : ∀ᶠ N in atTop,
      let A := ENNReal.ofReal (C * min (√(R N)) 1)
      A ≤ S N ∧ A ≤ E N ∧ S N ≤ I N ∧ E N ≤ I N ∧
        I N ≤ ENNReal.ofReal (3 * (2 * π)^2 * T * √(R N)) := by
    filter_upwards [hν,hm] with N hv h
    have hl := ENNReal.ofReal_le_ofReal (fixed_lower (τ := ν N) hσ hs.1 h.1)
    have ha : √(R N) = √(m N) * |σ-ν N| := by
      rw [show R N = (m N : ℝ) * (σ-ν N)^2 from rfl, sqrt_mul (Nat.cast_nonneg _), sqrt_sq_eq_abs]
    refine ⟨?_, ?_, le_iSup₂_of_le s ht le_rfl, (interval_bounds hT hσ hv h.1 h.2).2.1,
      fixed_upper hσ hv hT h.1 h.2⟩
    · rw [ha]
      exact hl.trans (marginal hσ hv ht h.1 h.2).1
    · rw [ha]
      exact hl.trans (essential_at hT hσ hv h.1 h.2 ht)
  exact ⟨tendsto_iff_truncated_sqrt hc hx (hb.mono fun _ h => h.1)
      (hb.mono fun _ h => h.2.2.1.trans h.2.2.2.2),
    tendsto_iff_truncated_sqrt hc hx (hb.mono fun _ h => h.2.1)
      (hb.mono fun _ h => h.2.2.2.1.trans h.2.2.2.2),
    tendsto_iff_truncated_sqrt hc hx (hb.mono fun _ h => h.1.trans h.2.2.1)
      (hb.mono fun _ h => h.2.2.2.2)⟩

end Checks.DiffusionGradient

end JabinWang
