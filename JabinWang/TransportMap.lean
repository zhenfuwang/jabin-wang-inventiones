import JabinWang.TransportOptimum

/-!
# Changing the underlying distance by a Lipschitz map

Push a transport plan forward on both coordinates. A Lipschitz
observation multiplies the transport bound by at most its constant.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
  {π : Measure (X × X)} {g : X → Y}

theorem IsTransportPlan.map (h : IsTransportPlan μ ν π) (hg : Measurable g) :
    IsTransportPlan (μ.map g) (ν.map g) (π.map (Prod.map g g)) := by
  have hm : Measurable (Prod.map g g) := (hg.comp measurable_fst).prodMk (hg.comp measurable_snd)
  constructor
  · rw [← h.first, Measure.map_map hg measurable_fst, Measure.map_map measurable_fst hm]
    rfl
  · rw [← h.second, Measure.map_map hg measurable_snd, Measure.map_map measurable_snd hm]
    rfl

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {p : ℝ} {L : ℝ≥0∞}

theorem transportMoment_map_le (π : Measure (X × X)) (hg : Measurable g)
    (hL : ∀ x y, edist (g x) (g y) ≤ L * edist x y) (hp : 0 < p) :
    transportMoment p (π.map (Prod.map g g)) ≤ L ^ p * transportMoment p π := by
  have hm : Measurable (Prod.map g g) := (hg.comp measurable_fst).prodMk (hg.comp measurable_snd)
  have hx : Measurable (fun z : X × X => edist z.1 z.2 ^ p) :=
    (measurable_fst.edist measurable_snd).pow_const _
  have hy : Measurable (fun z : Y × Y => edist z.1 z.2 ^ p) :=
    (measurable_fst.edist measurable_snd).pow_const _
  rw [transportMoment, transportMoment, lintegral_map hy hm, ← lintegral_const_mul _ hx]
  apply lintegral_mono
  intro z
  exact (ENNReal.rpow_le_rpow (hL z.1 z.2) hp.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp.le)

theorem wasserstein_map_le [CompactSpace X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hg : Measurable g) (hL : ∀ x y, edist (g x) (g y) ≤ L * edist x y) (hp : 0 < p) :
    wasserstein p (μ.map g) (ν.map g) ≤ L * wasserstein p μ ν := by
  obtain ⟨π, hπ, hc⟩ := optimal_plan hp μ ν
  refine ((hπ.map hg).wasserstein_le hp).trans ((ENNReal.rpow_le_rpow
    (transportMoment_map_le π hg hL hp) (by positivity : 0 ≤ 1 / p)).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one, hc]

end JabinWang
