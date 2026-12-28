import JabinWang.GreenPairMean
import JabinWang.GreenMassUpper

/-!
# Symmetric Green energy and integrability of the potential
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Metric Concentration

variable {n k : ℕ}

/-- Extended values retain the singularity of an arbitrary finite
measure. The real representative below is only used relative to
measures that are absolutely continuous with respect to volume. -/
def weight (ν : Measure (Cell m)) (y : Cell m) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (mean ν n y)

def profileOf (ν : Measure (Cell m)) (y : Cell m) := (weight ν y).toReal

def energy (μ ν : Measure (Cell m)) := ∫⁻ y, weight ν y ∂μ

theorem profile_nonneg (ν : Measure (Cell m)) (y : Cell m) :
    0 ≤ profileOf ν y := ENNReal.toReal_nonneg

theorem weight_measurable (ν : Measure (Cell m)) [IsFiniteMeasure ν] :
    Measurable (weight ν) :=
  Measurable.iSup fun n => (mean_measurable ν n).ennreal_ofReal

theorem profile_measurable (ν : Measure (Cell m)) [IsFiniteMeasure ν] :
    Measurable (profileOf ν) := (weight_measurable ν).ennreal_toReal

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem energy_eq (hm : 1 < m) :
    energy μ ν = ⨆ n, ENNReal.ofReal (∫ y, mean ν n y ∂μ) := by
  unfold energy weight
  have h := lintegral_iSup (μ := μ) (f := fun n y => ENNReal.ofReal (mean ν n y))
    (fun n => (mean_measurable ν n).ennreal_ofReal)
    (fun _ _ h y => ENNReal.ofReal_le_ofReal (mean_mono hm ν y h))
  exact h.trans (iSup_congr fun n =>
    (ofReal_integral_eq_lintegral_ofReal (mean_integrable μ ν n)
      (ae_of_all _ (mean_nonneg ν n))).symm)

theorem energy_symm (hm : 1 < m) : energy μ ν = energy ν μ := by
  rw [energy_eq hm,energy_eq hm]
  exact iSup_congr fun n => congrArg ENNReal.ofReal (mean_symm μ ν n)

theorem energy_volume (hm : 1 < m) (ν : Measure (Cell m)) [IsFiniteMeasure ν] :
    energy (torusVolume m) ν < ⊤ := by
  obtain ⟨C,hC,h⟩ := potential_mean_bound hm
  rw [energy_symm hm,energy_eq hm]
  refine lt_of_le_of_lt (iSup_le fun n => ?_)
    (ENNReal.ofReal_lt_top (r := ∫ _ : Cell m, C ∂ν))
  exact ENNReal.ofReal_le_ofReal (integral_mono (mean_integrable _ _ _) (integrable_const _)
    fun y => (mean_volume n y).trans_le (h _ (scale_mem n)))

theorem weight_finite (hm : 1 < m) (ν : Measure (Cell m)) [IsFiniteMeasure ν] :
    ∀ᵐ y ∂torusVolume m, weight ν y < ⊤ :=
  ae_lt_top (weight_measurable ν) (energy_volume hm ν).ne

theorem profile_integrable (hm : 1 < m) (ν : Measure (Cell m)) [IsFiniteMeasure ν] :
    Integrable (profileOf ν) (torusVolume m) :=
  integrable_toReal_of_lintegral_ne_top (weight_measurable ν).aemeasurable
    (energy_volume hm ν).ne

omit [IsFiniteMeasure μ] in
theorem integrable_profile_iff (hm : 1 < m) (ha : μ ≪ torusVolume m) :
    Integrable (profileOf ν) μ ↔ energy μ ν < ⊤ := by
  have he : (fun y => ENNReal.ofReal (profileOf ν y)) =ᵐ[μ] weight ν := by
    have hf : ∀ᵐ y ∂μ, weight ν y < ⊤ := ha.ae_le (weight_finite hm ν)
    exact hf.mono fun _ hy => ENNReal.ofReal_toReal hy.ne
  unfold energy
  rw [← lintegral_congr_ae he]
  exact ⟨fun h => (hasFiniteIntegral_iff_ofReal (ae_of_all μ (profile_nonneg ν))).mp h.2,
    fun h => ⟨(profile_measurable ν).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all μ (profile_nonneg ν))).mpr h⟩⟩

end Shear.Green

end

end JabinWang
