import JabinWang.TransportLimit

/-!
# Optimal plans on the compact torus and other compact metric spaces

The transport infimum is finite and attained. In particular its value
vanishes exactly for identical laws.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : Measure X} {π : Measure (X × X)} {p : ℝ}

omit [SecondCountableTopology X] [BorelSpace X] [MetricSpace X] in
theorem IsTransportPlan.swap (h : IsTransportPlan μ ν π) :
    IsTransportPlan ν μ (π.map Prod.swap) := by
  constructor
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h.second
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h.first

theorem transportMoment_swap (p : ℝ) (π : Measure (X × X)) :
    transportMoment p (π.map Prod.swap) = transportMoment p π := by
  have hc : Measurable (fun z : X × X => edist z.1 z.2 ^ p) :=
    (measurable_fst.edist measurable_snd).pow_const _
  rw [transportMoment, lintegral_map hc measurable_swap]
  exact lintegral_congr fun x => by simp only [Prod.fst_swap, Prod.snd_swap, edist_comm x.2]

variable [CompactSpace X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem wasserstein_lt_top (hp : 0 < p) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : wasserstein p μ ν < ∞ := by
  have h := isTransportPlan_independent (μ := μ) (ν := ν) (by simp)
  haveI := h.probability
  refine (h.wasserstein_le hp).trans_lt (lt_top_iff_ne_top.mpr ?_)
  rw [transportMoment_real hp]
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

theorem optimal_plan (hp : 0 < p) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π, IsTransportPlan μ ν π ∧ transportMoment p π ^ (1 / p) = wasserstein p μ ν := by
  let l := 𝓝[>] (wasserstein p μ ν)
  haveI : l.NeBot := nhdsGT_neBot_of_exists_gt ⟨∞, wasserstein_lt_top hp μ ν⟩
  have h (σ : Measure X) : ContinuousIntegralLimit (fun _ => σ) l σ :=
    fun _ _ => tendsto_const_nhds
  obtain ⟨π, hπ, hc⟩ := exists_limit_plan hp (h μ) (h ν) (Eventually.of_forall fun _ => by
    infer_instance) (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
  exact ⟨π, hπ, le_antisymm hc (hπ.wasserstein_le hp)⟩

theorem wasserstein_comm (hp : 0 < p) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : wasserstein p μ ν = wasserstein p ν μ := by
  suffices h : ∀ (a b : Measure X) [IsProbabilityMeasure a] [IsProbabilityMeasure b],
      wasserstein p a b ≤ wasserstein p b a from le_antisymm (h μ ν) (h ν μ)
  intro a b _ _
  obtain ⟨π, hπ, he⟩ := optimal_plan hp b a
  exact (hπ.swap.wasserstein_le hp).trans_eq (by rw [transportMoment_swap, he])

theorem wasserstein_eq_zero_iff (hp : 0 < p) : wasserstein p μ ν = 0 ↔ μ = ν := by
  refine ⟨fun he => ?_, fun h => by rw [h, wasserstein_self ν hp]⟩
  obtain ⟨π, hπ, hc⟩ := optimal_plan hp μ ν
  rw [he, one_div] at hc
  have hm : transportMoment p π = 0 := by
    have h := congrArg (fun x : ℝ≥0∞ => x ^ p) hc
    simpa only [ENNReal.rpow_inv_rpow hp.ne', ENNReal.zero_rpow_of_pos hp] using h
  have hmeas : Measurable (fun z : X × X => edist z.1 z.2 ^ p) :=
    (measurable_fst.edist measurable_snd).pow_const _
  have ha := (lintegral_eq_zero_iff hmeas).mp hm
  rw [← hπ.first, ← hπ.second]
  apply Measure.map_congr
  filter_upwards [ha] with z hz
  exact edist_eq_zero.mp (((ENNReal.rpow_eq_zero_iff.mp hz).resolve_right
    fun h => hp.not_ge h.2.le).1)

end JabinWang
