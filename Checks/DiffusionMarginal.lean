import Checks.DiffusionWindow
import Checks.HeatTensors
import Checks.SharpProfile
import JabinWang.TensorTiltDistance
import JabinWang.TraceMarginal

/-!
# Sharp uniform error in the time supremum of heat marginals
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}

theorem marginal (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hs : s ∈ Icc 0 T)
    (hk : 0 < k) (hle : k ≤ N) :
    let D := min (√k * |heatAmplitude τ s - heatAmplitude σ s|) 1
    let L := marginalError (torusVolume 2) k (heatParticles N τ T s) (heatProfile σ s)
    ENNReal.ofReal (D/16) ≤ L ∧ L ≤ ENNReal.ofReal (2 * D) := by
  rw [heatParticles_at N τ hs]
  have h (a : ℝ) (ha : 0 ≤ a) : |heatAmplitude a s| ≤ 1/2 := by
    rw [abs_of_pos (heatAmplitude_pos _ _)]
    exact amplitude_half ha hs.1
  exact SharpHeat.cosine_mode.tilt_distance_gap hk hle
    ((h τ hτ).trans (by norm_num)) (h σ hσ)

theorem marginal_upper (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hs : s ∈ Icc 0 T)
    (hk : 0 < k) (hle : k ≤ N) :
    marginalError (torusVolume 2) k (heatParticles N τ T s) (heatProfile σ s) ≤
      ENNReal.ofReal (3 * min (√k * scale σ τ T) 1) := by
  refine (marginal hσ hτ hs hk hle).2.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  have he := mul_le_mul_of_nonneg_left (window_upper hσ hτ hs) (sqrt_nonneg k)
  exact le_min (by linarith only [he, min_le_left (√k *
    |heatAmplitude τ s - heatAmplitude σ s|) 1]) (by
      linarith only [min_le_right (√k * |heatAmplitude τ s - heatAmplitude σ s|) 1])

theorem essential_at (hT : 0 < T) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hk : 0 < k) (hle : k ≤ N) {w : ℝ} (ht : w ∈ Icc 0 T) :
    ENNReal.ofReal (min (√k * |heatAmplitude τ w - heatAmplitude σ w|) 1 / 16) ≤
      essentialMarginalError k (heatParticles N τ T) (heatProfile σ) T := by
  let G := fun s => ENNReal.ofReal (min (√k * |heatAmplitude τ s - heatAmplitude σ s|) 1 / 16)
  have hc : Continuous G := by
    apply ENNReal.continuous_ofReal.comp
    unfold heatAmplitude
    fun_prop
  haveI := traceFilter_neBot hT ht
  have hb : G w ≤ essentialMarginalError k (heatParticles N τ T) (heatProfile σ) T := by
    refine le_of_tendsto ((hc.tendsto w).mono_left (show traceFilter T w ≤ 𝓝 w from inf_le_left)) ?_
    apply Eventually.filter_mono (show traceFilter T w ≤ ae (volume.restrict (Icc 0 T))
      from inf_le_right)
    filter_upwards [ae_restrict_mem measurableSet_Icc, ENNReal.ae_le_essSup
      (μ := volume.restrict (Icc 0 T)) (fun s => marginalError (torusVolume 2) k
        (heatParticles N τ T s) (heatProfile σ s))] with s hs he
    exact (marginal hσ hτ hs hk hle).1.trans he
  exact hb

theorem essential_lower (hT : 0 < T) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hk : 0 < k) (hle : k ≤ N) :
    ENNReal.ofReal (exp (-1)/32 * min (√k * scale σ τ T) 1) ≤
      essentialMarginalError k (heatParticles N τ T) (heatProfile σ) T := by
  have hb := essential_at hT hσ hτ hk hle (window_mem hT.le hσ hτ)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hb
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
  have hl := mul_le_mul_of_nonneg_left (window_lower hT.le hσ hτ) (sqrt_nonneg k)
  have hs := mul_le_mul_of_nonneg_left (min_le_left (√k * scale σ τ T) 1) (exp_pos (-1)).le
  have hu := mul_le_mul_of_nonneg_left (min_le_right (√k * scale σ τ T) 1) (exp_pos (-1)).le
  exact le_min (by linarith only [hl,hs])
    (by linarith only [hu, exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)])

theorem interval_bounds (hT : 0 < T) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hk : 0 < k) (hle : k ≤ N) :
    let D := min (√k * scale σ τ T) 1
    let E := essentialMarginalError k (heatParticles N τ T) (heatProfile σ) T
    let I := intervalMarginalError k (heatParticles N τ T) (heatProfile σ) T
    ENNReal.ofReal (exp (-1)/32 * D) ≤ E ∧ E ≤ I ∧ I ≤ ENNReal.ofReal (3 * D) := by
  refine ⟨essential_lower hT hσ hτ hk hle, ?_, iSup₂_le fun s hs =>
    marginal_upper hσ hτ hs hk hle⟩
  apply essSup_le_of_ae_le
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact le_iSup₂_of_le s hs le_rfl

end Checks.DiffusionGradient

end JabinWang
