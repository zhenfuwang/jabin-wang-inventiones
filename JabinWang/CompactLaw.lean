import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Weak limits of probability laws on a compact space

Take the ultrafilter limit of integration on continuous functions.
Positivity and the constant test give a probability measure by the
Riesz–Markov–Kakutani theorem. The laws need only be normalized
eventually along the given filter.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped CompactlySupported Topology ENNReal

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : ι → Measure X} {l l' : Filter ι} {ν ν' : Measure X}

/-- Weak convergence tested against real continuous functions on a compact space. -/
def ContinuousIntegralLimit (μ : ι → Measure X) (l : Filter ι) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f →
    Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν))

theorem ContinuousIntegralLimit.mono (h : ContinuousIntegralLimit μ l ν) (hl : l' ≤ l) :
    ContinuousIntegralLimit μ l' ν :=
  fun f hf => (h f hf).mono_left hl

theorem ContinuousIntegralLimit.congr {μ' : ι → Measure X} (h : ContinuousIntegralLimit μ l ν)
    (he : μ =ᶠ[l] μ') : ContinuousIntegralLimit μ' l ν := by
  intro f hf
  apply (h f hf).congr'
  filter_upwards [he] with i hi
  rw [hi]

variable [BorelSpace X]

theorem ContinuousIntegralLimit.map {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (h : ContinuousIntegralLimit μ l ν) {g : X → Y} (hg : Continuous g) :
    ContinuousIntegralLimit (fun i => (μ i).map g) l (ν.map g) := by
  intro f hf
  simp_rw [integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable]
  exact h _ (hf.comp hg)

theorem ContinuousIntegralLimit.unique [HasOuterApproxClosed X] [l.NeBot]
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (h : ContinuousIntegralLimit μ l ν)
    (h' : ContinuousIntegralLimit μ l ν') : ν = ν' :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f =>
    tendsto_nhds_unique (h f f.continuous) (h' f f.continuous)

variable [CompactSpace X] [T2Space X] {U : Ultrafilter ι}

omit [BorelSpace X] [T2Space X] in
private theorem limit_continuous_test
    (h : ∀ᶠ i in (U : Filter ι), IsProbabilityMeasure (μ i)) (f : C_c(X, ℝ)) :
    ∃ a : ℝ, Tendsto (fun i => ∫ x, f x ∂μ i) (U : Filter ι) (𝓝 a) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  let g := fun i => ∫ x, f x ∂μ i
  have hb : ∀ᶠ i in (U : Filter ι), g i ∈ Icc (-M) M := by
    filter_upwards [h] with i hi
    rw [mem_Icc, ← abs_le, ← Real.norm_eq_abs]
    have he := norm_integral_le_of_norm_le_const (μ := μ i) (ae_of_all _ fun x => hM x (mem_univ x))
    simpa [g] using he
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map g) hb
  exact ⟨a, ha⟩

/-- Compactness for probability measures, with the limiting filter prescribed. -/
theorem compact_law_limit (h : ∀ᶠ i in (U : Filter ι), IsProbabilityMeasure (μ i)) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ContinuousIntegralLimit μ (U : Filter ι) ν := by
  choose L hL using limit_continuous_test h
  have ha (f g : C_c(X, ℝ)) : L (f + g) = L f + L g := by
    refine tendsto_nhds_unique (hL _) (((hL f).add (hL g)).congr' ?_)
    filter_upwards [h] with i hi
    exact (integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)).symm
  have hs (a : ℝ) (f : C_c(X, ℝ)) : L (a • f) = a • L f := by
    refine tendsto_nhds_unique (hL _) (((hL f).const_mul a).congr' ?_)
    filter_upwards with i
    exact (integral_const_mul a (fun x => f x)).symm
  let T : C_c(X, ℝ) →ₗ[ℝ] ℝ := ⟨⟨L, ha⟩, hs⟩
  have hpos : ∀ f : C_c(X, ℝ), 0 ≤ f → 0 ≤ T f := by
    intro f hf
    exact ge_of_tendsto (hL f) (Eventually.of_forall fun _ => integral_nonneg fun x => hf x)
  let Λ := PositiveLinearMap.mk₀ T hpos
  let ν := RealRMK.rieszMeasure Λ
  have hc : ContinuousIntegralLimit μ (U : Filter ι) ν := by
    intro f hf
    let g : C_c(X, ℝ) := ⟨⟨f, hf⟩, HasCompactSupport.of_compactSpace f⟩
    change Tendsto _ _ (𝓝 (∫ x, g x ∂RealRMK.rieszMeasure Λ))
    rw [RealRMK.integral_rieszMeasure]
    exact hL g
  have hm : (∫ _ : X, (1 : ℝ) ∂ν) = 1 := by
    refine tendsto_nhds_unique (hc _ continuous_const) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with i hi
    simp
  refine ⟨ν, ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩, hc⟩
  simpa [Measure.real] using hm

end JabinWang
