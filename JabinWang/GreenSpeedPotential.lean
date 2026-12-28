import JabinWang.GreenRepresentation
import JabinWang.DensityImage

/-!
# The Green potential of a speed and the symmetric pairing criterion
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

/-- The potential of the absolute speed, with a real value assigned on
the exceptional volume-null set where the extended potential is infinite. -/
def cost (g : Cell m → ℝ) := profileOf (lawOfDensity (torusVolume m) (fun y => ‖g y‖))

theorem cost_nonneg (g : Cell m → ℝ) (y : Cell m) : 0 ≤ cost g y :=
  profile_nonneg _ _

variable {g : Cell m → ℝ}

theorem speed_finite (hg : Integrable g (torusVolume m)) :
    IsFiniteMeasure (lawOfDensity (torusVolume m) (fun y => ‖g y‖)) :=
  ⟨by
    rw [lawOfDensity_mass hg.norm (ae_of_all _ fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_lt_top⟩

theorem cost_measurable (hg : Integrable g (torusVolume m)) : Measurable (cost g) := by
  haveI := speed_finite hg
  exact profile_measurable _

theorem cost_integrable (hm : 1 < m) (hg : Integrable g (torusVolume m)) :
    Integrable (cost g) (torusVolume m) := by
  haveI := speed_finite hg
  exact profile_integrable hm _

theorem weighted_energy_iff [IsFiniteMeasure ν] (hm : 1 < m)
    (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    Integrable g (weightedVolume ν) ↔
      energy ν (lawOfDensity (torusVolume m) (fun y => ‖g y‖)) < ⊤ := by
  haveI := speed_finite hi
  have ha : lawOfDensity (torusVolume m) (fun y => ‖g y‖) ≪ torusVolume m :=
    withDensity_absolutelyContinuous _ _
  rw [energy_symm hm,← integrable_profile_iff hm ha,
    weightedVolume,← integrable_norm_iff hg.aestronglyMeasurable,
    density_integrable (profile_measurable ν) (ae_of_all _ (profile_nonneg ν)),
    density_integrable hg.norm (ae_of_all _ fun _ => norm_nonneg _)]
  simp only [mul_comm]

theorem Transport.energy_iff [IsProbabilityMeasure ν] [IsFiniteMeasure μ]
    (h : Transport ν μ σ B T) (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (ha : μ ≪ torusVolume m) (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    Integrable g μ ↔ energy ν (lawOfDensity (torusVolume m) (fun y => ‖g y‖)) < ⊤ :=
  (h.weighted_iff hm hσ hB hT ha hi).trans (weighted_energy_iff hm hg hi)

theorem Transport.cost_iff [IsProbabilityMeasure ν] [IsFiniteMeasure μ]
    (h : Transport ν μ σ B T) (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (ha : μ ≪ torusVolume m) (hb : ν ≪ torusVolume m)
    (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    Integrable g μ ↔ Integrable (cost g) ν := by
  haveI := speed_finite hi
  exact (h.energy_iff hm hσ hB hT ha hg hi).trans (integrable_profile_iff hm hb).symm

end Shear.Green

end

end JabinWang
