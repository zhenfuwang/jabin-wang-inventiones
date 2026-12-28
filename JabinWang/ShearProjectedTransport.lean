import JabinWang.ShearCoordinateProjection
import JabinWang.GreenSpeedPotential

/-!
# Coordinate projections preserve transverse transport inequalities
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}


variable {a b δ r L : ℝ}

variable {d : ℕ} {ι : Fin m ↪ Fin d} {ν ξ : Measure (Cell d)}

theorem coordinates_ac (ι : Fin m ↪ Fin d) (ha : ν ≪ torusVolume d) :
    ν.map (coordinates ι) ≪ torusVolume m :=
  (ha.map (coordinates ι).continuous.measurable).trans
    (by rw [(coordinates_preserving ι).map_eq])

theorem coordinates_transport (ι : Fin m ↪ Fin d) (h : Transport ν ξ σ B T) :
    Transport (ν.map (coordinates ι)) (ξ.map (coordinates ι)) σ B T := by
  have he := (coordinates ι).continuous.measurable
  refine ⟨?_,?_,?_⟩
  · rw [Measure.real,Measure.map_apply (coordinates ι).continuous.measurable MeasurableSet.univ,
      preimage_univ]
    exact h.mass
  · intro u hu hn
    rw [integral_map he.aemeasurable (lower_continuous σ B hu).aestronglyMeasurable,
      integral_map he.aemeasurable hu.1.continuous.aestronglyMeasurable]
    simpa only [lower,coordinates_lap hu,coordinates_slope hu,Function.comp_apply] using
      h.forward _ (coordinates_test hu ι) (fun _ => hn _)
  intro u hu hn
  rw [integral_map he.aemeasurable (upper_continuous σ B hu).aestronglyMeasurable,
    integral_map he.aemeasurable hu.1.continuous.aestronglyMeasurable]
  simpa only [upper,coordinates_lap hu,coordinates_slope hu,Function.comp_apply] using
    h.backward _ (coordinates_test hu ι) (fun _ => hn _)

theorem projected_cost_iff [IsProbabilityMeasure ν] [IsFiniteMeasure ξ]
    (ι : Fin m ↪ Fin d) (h : Transport ν ξ σ B T)
    (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (ha : ξ ≪ torusVolume d) (hb : ν ≪ torusVolume d)
    (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    Integrable (g ∘ coordinates ι) ξ ↔ Integrable (Green.cost g ∘ coordinates ι) ν := by
  have he := (coordinates ι).continuous.measurable
  haveI : IsProbabilityMeasure (ν.map (coordinates ι)) :=
    Measure.isProbabilityMeasure_map he.aemeasurable
  rw [← integrable_map_measure hg.aestronglyMeasurable he.aemeasurable,
    ← integrable_map_measure (Green.cost_measurable hi).aestronglyMeasurable he.aemeasurable]
  exact (coordinates_transport ι h).cost_iff hm hσ hB hT
    (coordinates_ac ι ha) (coordinates_ac ι hb) hg hi

end Shear

end

end JabinWang
