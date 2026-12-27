import JabinWang.CompactLaw
import JabinWang.TransportPlan

/-!
# Closedness of the transport constraints

When the marginals converge weakly on a compact metric space, a common
limit of nearly optimal plans retains both marginal constraints. Continuity
of the cost controls the limiting moment, even along a nonsequential
filter of good times.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {ι X : Type*} [MeasurableSpace X] [MetricSpace X]
  {μ ν : Measure X} {π : Measure (X × X)} {p : ℝ} {b : ℝ≥0∞}

omit [MetricSpace X] in
theorem IsTransportPlan.probability [IsProbabilityMeasure μ] (h : IsTransportPlan μ ν π) :
    IsProbabilityMeasure π :=
  ⟨h.mass.trans measure_univ⟩

theorem exists_plan_of_wasserstein_lt (hp : 0 < p) (h : wasserstein p μ ν < b) :
    ∃ π, IsTransportPlan μ ν π ∧ transportMoment p π ^ (1 / p) < b := by
  rw [wasserstein, one_div, ← ENNReal.rpow_lt_rpow_iff hp, ENNReal.rpow_inv_rpow hp.ne',
    iInf_lt_iff] at h
  obtain ⟨π, hπ⟩ := h
  obtain ⟨ha, hb⟩ := iInf_lt_iff.mp hπ
  exact ⟨π, ha, by rw [one_div, ← ENNReal.rpow_lt_rpow_iff hp,
    ENNReal.rpow_inv_rpow hp.ne']; exact hb⟩

variable [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]
  {m n : ι → Measure X} {γ : ι → Measure (X × X)} {l : Filter ι}

theorem transportMoment_real (hp : 0 < p) (π : Measure (X × X)) [IsFiniteMeasure π] :
    transportMoment p π = ENNReal.ofReal (∫ z, dist z.1 z.2 ^ p ∂π) := by
  have hc : Continuous (fun z : X × X => dist z.1 z.2 ^ p) :=
    (continuous_fst.dist continuous_snd).rpow_const fun _ => Or.inr hp.le
  rw [ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun _ => Real.rpow_nonneg dist_nonneg _)]
  simp only [transportMoment, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]

theorem ContinuousIntegralLimit.cost [IsFiniteMeasure π] (h : ContinuousIntegralLimit γ l π)
    (hf : ∀ᶠ i in l, IsFiniteMeasure (γ i)) (hp : 0 < p) :
    Tendsto (fun i => transportMoment p (γ i) ^ (1 / p)) l
      (𝓝 (transportMoment p π ^ (1 / p))) := by
  have hc : Continuous (fun z : X × X => dist z.1 z.2 ^ p) :=
    (continuous_fst.dist continuous_snd).rpow_const fun _ => Or.inr hp.le
  rw [transportMoment_real hp]
  refine ((ENNReal.tendsto_ofReal (h _ hc)).ennrpow_const (1 / p)).congr' ?_
  filter_upwards [hf] with i hi
  rw [transportMoment_real hp]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [CompactSpace X] in
theorem ContinuousIntegralLimit.plan [l.NeBot] [IsFiniteMeasure π]
    (h : ContinuousIntegralLimit γ l π) (hm : ContinuousIntegralLimit m l μ)
    (hn : ContinuousIntegralLimit n l ν) (ha : ∀ᶠ i in l, IsTransportPlan (m i) (n i) (γ i)) :
    IsTransportPlan μ ν π := by
  constructor
  · exact ((h.map continuous_fst).congr (ha.mono fun _ hi => hi.first)).unique hm
  · exact ((h.map continuous_snd).congr (ha.mono fun _ hi => hi.second)).unique hn

/-- A limiting plan satisfies the limiting bound. The strict inequalities on
the approximating costs allow arbitrary nearly optimal plans. -/
theorem exists_limit_plan [l.NeBot] (hp : 0 < p)
    (hm : ContinuousIntegralLimit m l μ) (hn : ContinuousIntegralLimit n l ν)
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (m i))
    {B : ι → ℝ≥0∞} (hb : Tendsto B l (𝓝 b))
    (hu : ∀ᶠ i in l, wasserstein p (m i) (n i) < B i) :
    ∃ π, IsTransportPlan μ ν π ∧ transportMoment p π ^ (1 / p) ≤ b := by
  have hex (i : ι) : ∃ π, wasserstein p (m i) (n i) < B i →
      IsTransportPlan (m i) (n i) π ∧ transportMoment p π ^ (1 / p) < B i := by
    by_cases hi : wasserstein p (m i) (n i) < B i
    · obtain ⟨π, hπ⟩ := exists_plan_of_wasserstein_lt hp hi
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨0, fun hh => (hi hh).elim⟩
  choose γ hγ using hex
  let U := Ultrafilter.of l
  have hl : (U : Filter ι) ≤ l := Ultrafilter.of_le _
  have ha : ∀ᶠ i in (U : Filter ι), IsTransportPlan (m i) (n i) (γ i) ∧
      transportMoment p (γ i) ^ (1 / p) < B i := (hu.filter_mono hl).mono hγ
  have he : ∀ᶠ i in (U : Filter ι), IsProbabilityMeasure (γ i) := by
    filter_upwards [ha, hprob.filter_mono hl] with i hi hmi
    exact hi.1.probability
  obtain ⟨π, hπ, hw⟩ := compact_law_limit he
  have hf : ∀ᶠ i in (U : Filter ι), IsFiniteMeasure (γ i) := he.mono fun _ hi => by infer_instance
  exact ⟨π, hw.plan (hm.mono hl) (hn.mono hl) (ha.mono fun _ hi => hi.1),
    le_of_tendsto_of_tendsto (hw.cost hf hp) (hb.mono_left hl) (ha.mono fun _ hi => hi.2.le)⟩

theorem wasserstein_le_of_limit [l.NeBot] (hp : 0 < p)
    (hm : ContinuousIntegralLimit m l μ) (hn : ContinuousIntegralLimit n l ν)
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (m i))
    (hu : ∀ᶠ i in l, wasserstein p (m i) (n i) ≤ b) :
    wasserstein p μ ν ≤ b := by
  by_contra! h
  obtain ⟨a, hba, ha⟩ := exists_between h
  obtain ⟨π, hπ, hc⟩ := exists_limit_plan hp hm hn hprob
    (tendsto_const_nhds (x := a)) (hu.mono fun _ hi => hi.trans_lt hba)
  exact (hπ.wasserstein_le hp).not_gt (hc.trans_lt ha)

end JabinWang
