import JabinWang.JointEntropy
import JabinWang.ParticleSelection
import JabinWang.ClusterKL

/-!
# Essential suprema of the full joint entropy and distance
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped Topology ENNReal


variable {N d : ℕ} {T t : ℝ} {B : ℝ → ℝ}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {p : (Fin N → Cell d) → ℝ}
  {v : ℝ → Cell d → ℝ}

local notation "ν" => Measure.pi (fun _ : Fin N => torusVolume d)

noncomputable def essentialAbsoluteKL (ρ : ℝ → (Fin N → Cell d) → ℝ) (T : ℝ) :=
  essSup (fun t => absoluteKL (Measure.pi fun _ => torusVolume d) (ρ t))
    (volume.restrict (Icc 0 T))

noncomputable def essentialJointError (ρ : ℝ → (Fin N → Cell d) → ℝ) (T : ℝ) :=
  essSup (fun t => eLpNorm (ρ t - fun _ => (1 : ℝ)) 1 (Measure.pi fun _ => torusVolume d))
    (volume.restrict (Icc 0 T))

theorem EssentialCluster.total_entropy (h : EssentialCluster ρ p T t) (hN : 0 < N)
    (ht : t ∈ Icc 0 T) (ha : ProbabilityData ρ T)
    (hm : Measurable p) (hp : ∀ x, 0 ≤ p x) (hn : (∫ x, p x ∂ν) = 1) :
    absoluteKL ν p ≤ essentialAbsoluteKL ρ T := by
  have hv : ReferenceVersion (fun _ _ => 1) (fun _ (_ : Cell d) => 1) T 1 :=
    ⟨uniformTraceReference d T, ae_eq_refl _, ae_of_all _ fun _ => ae_eq_refl _⟩
  have hh : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      particleKL (torusVolume d) (ρ s) (fun _ => 1) ≤ essentialAbsoluteKL ρ T / N := by
    filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (Icc 0 T))
      (fun s => absoluteKL ν (ρ s))] with s hs
    rw [particleKL_uniform]
    exact ENNReal.div_le_div_right hs _
  have hu := h.kl_le hN ht ha hv hm hp hn continuousWithinAt_const hh
  rw [particleKL_uniform] at hu
  have hl := mul_le_mul_of_nonneg_left hu (zero_le (N:ℝ≥0∞))
  rwa [ENNReal.mul_div_cancel (by positivity) (by finiteness),
    ENNReal.mul_div_cancel (by positivity) (by finiteness)] at hl

theorem EssentialCluster.joint_error (h : EssentialCluster ρ p T t) (ha : ProbabilityData ρ T)
    (hm : Measurable p) (hn : (∫ x, p x ∂ν) = 1) :
    eLpNorm (p - fun _ => (1 : ℝ)) 1 ν ≤ essentialJointError ρ T := by
  obtain ⟨l, hl, hle, hlim⟩ := h
  have hp := integrable_of_integral_eq_one hn
  have hc := integrable_const (μ := ν) (1 : ℝ)
  obtain ⟨φ, hφ, hb, he⟩ := l1_sign_test hm measurable_const hp hc
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hp.sub hc), he]
  refine le_of_tendsto (ENNReal.tendsto_ofReal
    ((hlim φ hφ ⟨1, hb⟩).sub_const (∫ x, 1 * φ x ∂ν))) ?_
  apply Eventually.filter_mono (hle.trans inf_le_right)
  filter_upwards [ha.probability, ENNReal.ae_le_essSup (μ := volume.restrict (Icc 0 T))
    (fun s => eLpNorm (ρ s - fun _ => (1 : ℝ)) 1 ν)] with s hs he'
  exact (l1_test_le (integrable_of_integral_eq_one hs.2) hc hφ hb).trans he'

theorem ClosedTraces.joint_suprema (h : ClosedTraces ρ q v T B) (hN : 0 < N)
    (ha : ProbabilityData ρ T) :
    intervalAbsoluteKL q T = essentialAbsoluteKL ρ T ∧
      intervalJointError q T = essentialJointError ρ T := by
  refine ⟨le_antisymm (iSup₂_le fun s hs => (h.essential hs).total_entropy hN hs ha
    h.measurable.of_uncurry_left (h.nonneg s) (h.mass s hs)) ?_,
    le_antisymm (iSup₂_le fun s hs => (h.essential hs).joint_error ha
      h.measurable.of_uncurry_left (h.mass s hs)) ?_⟩
  · apply essSup_le_of_ae_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, h.agree] with s hs he
    exact le_iSup₂_of_le s hs (densityKL_congr he (ae_eq_refl (fun _ => 1))).ge
  · apply essSup_le_of_ae_le
    filter_upwards [ae_restrict_mem measurableSet_Icc, h.agree] with s hs he
    exact le_iSup₂_of_le s hs (eLpNorm_congr_ae (p := 1)
      (he.sub (ae_eq_refl (fun _ => (1:ℝ))))).ge

end JabinWang
