import JabinWang.TransportGluing
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Triangle inequality for Wasserstein distance

The cost of the projection to the two endpoints is bounded by
Minkowski's inequality on the common space of triples.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] {p : ℝ}

theorem transportMoment_eLpNorm (π : Measure (X × X)) (hp : 0 < p) :
    transportMoment p π ^ (1 / p) =
      eLpNorm (fun z : X × X => dist z.1 z.2) (ENNReal.ofReal p) π := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  simp only [transportMoment, Real.enorm_eq_ofReal dist_nonneg, edist_dist]

variable [BorelSpace X] [SecondCountableTopology X]

theorem transportMoment_map_norm {Ω : Type*} [MeasurableSpace Ω] (ω : Measure Ω)
    {g : Ω → X × X} (hg : Measurable g) (hp : 0 < p) :
    transportMoment p (ω.map g) ^ (1 / p) =
      eLpNorm (fun z => dist (g z).1 (g z).2) (ENNReal.ofReal p) ω := by
  have hm : Measurable (fun z : X × X => dist z.1 z.2) := measurable_fst.dist measurable_snd
  rw [transportMoment_eLpNorm _ hp, eLpNorm_map_measure hm.aestronglyMeasurable hg.aemeasurable]
  rfl

omit [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace X] in
private theorem triple_distance (z : X × X × X) :
    ‖dist z.2.1 z.2.2‖ ≤ ‖dist z.1 z.2.1 + dist z.1 z.2.2‖ := by
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg),
    dist_comm z.1 z.2.1]
  exact dist_triangle _ _ _

theorem transportMoment_triangle (ω : Measure (X × X × X)) (hp : 1 ≤ p) :
    transportMoment p (ω.map Prod.snd) ^ (1 / p) ≤
      transportMoment p (ω.map leftPair) ^ (1 / p) +
      transportMoment p (ω.map rightPair) ^ (1 / p) := by
  let a := fun z : X × X × X => dist z.1 z.2.1
  let b := fun z : X × X × X => dist z.1 z.2.2
  let c := fun z : X × X × X => dist z.2.1 z.2.2
  have ha : Measurable a := measurable_fst.dist (measurable_fst.comp measurable_snd)
  have hb : Measurable b := measurable_fst.dist (measurable_snd.comp measurable_snd)
  have hp' := zero_lt_one.trans_le hp
  rw [transportMoment_map_norm _ measurable_snd hp', transportMoment_map_norm _ measurable_leftPair hp',
    transportMoment_map_norm _ measurable_rightPair hp']
  have h : eLpNorm c (ENNReal.ofReal p) ω ≤ eLpNorm (a + b) (ENNReal.ofReal p) ω :=
    eLpNorm_mono (fun z => triple_distance z)
  exact h.trans (eLpNorm_add_le ha.aestronglyMeasurable hb.aestronglyMeasurable
    (ENNReal.one_le_ofReal.mpr hp))

theorem wasserstein_triangle [CompactSpace X] (hp : 1 ≤ p) (μ ν ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    wasserstein p μ ξ ≤ wasserstein p μ ν + wasserstein p ν ξ := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨π, hπ, he⟩ := optimal_plan hp' ν μ
  obtain ⟨γ, hγ, he'⟩ := optimal_plan hp' ν ξ
  obtain ⟨ω, hl, hr, hω⟩ := hπ.glue hγ
  refine ((hω.wasserstein_le hp').trans (transportMoment_triangle ω hp)).trans_eq ?_
  rw [hl, hr, he, he', wasserstein_comm hp' ν μ]

end JabinWang
