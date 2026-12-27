import Checks.SharpSolution

/-!
# Matching lower and upper bounds for the marginal error

The essential supremum sees the lower bound at time zero because
the lower comparison function is continuous on a right neighborhood
of zero. No value assigned at a single time is used in isolation.
-/

namespace JabinWang.Checks.SharpHeat
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {k N : ℕ} {s t : ℝ}

theorem marginal (hk : 0 < k) (hkN : k ≤ N) (hs : s ∈ Icc 0 t) :
    let L := marginalError (torusVolume 2) k (particles t N s) (fun _ => 1)
    ENNReal.ofReal (√k * amplitude N s / 4) ≤ L ∧
      L ≤ ENNReal.ofReal (√k * amplitude N s) := by
  have hN := hk.trans_le hkN
  rw [particles_eq hN hs]
  exact cosine_mode.marginal_error hk hkN (amplitude_pos hN _)
    (amplitude_le hN hs.1) (amplitude_small hk hkN hs.1)

/-- The constants do not depend on N, k or the observation horizon. -/
theorem essential_distance (hk : 0 < k) (hkN : k ≤ N) (ht : 0 < t) :
    let L := essentialMarginalError k (particles t N) (fun _ _ => 1) t
    ENNReal.ofReal (√((k : ℝ) / N) / 8) ≤ L ∧
      L ≤ ENNReal.ofReal (√((k : ℝ) / N) / 2) := by
  intro L
  have h₀ : √k * amplitude N 0 = √((k : ℝ) / N) / 2 := by
    rw [amplitude_zero, Real.sqrt_div (Nat.cast_nonneg k)]
    ring
  constructor
  · let G := fun q => ENNReal.ofReal (√k * amplitude N q / 4)
    have hc : Continuous G := by
      apply ENNReal.continuous_ofReal.comp
      unfold amplitude heatAmplitude
      fun_prop
    have he : G 0 = ENNReal.ofReal (√((k : ℝ) / N) / 8) := by
      unfold G
      rw [h₀]
      congr 1
      ring
    rw [← he]
    haveI := traceFilter_neBot ht (left_mem_Icc.mpr ht.le)
    refine le_of_tendsto ((hc.tendsto 0).mono_left (show traceFilter t 0 ≤ 𝓝 0 from inf_le_left)) ?_
    apply Filter.Eventually.filter_mono (show traceFilter t 0 ≤ ae (volume.restrict (Icc 0 t))
      from inf_le_right)
    filter_upwards [ae_restrict_mem measurableSet_Icc, ENNReal.ae_le_essSup
      (μ := volume.restrict (Icc 0 t)) (fun q => marginalError (torusVolume 2) k
        (particles t N q) (fun _ => 1))] with q hq he'
    exact (marginal hk hkN hq).1.trans he'
  · apply essSup_le_of_ae_le
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    exact (marginal hk hkN hq).2.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (amplitude_mono N hq.1) (Real.sqrt_nonneg _)).trans_eq h₀))

end JabinWang.Checks.SharpHeat
