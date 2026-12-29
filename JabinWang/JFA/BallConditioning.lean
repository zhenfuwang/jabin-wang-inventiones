import JabinWang.JFA.TaggedRows
import JabinWang.JFA.ExponentialData

/-!
# Conditioning the reference law on a proper closed ball

A positive density on nontrivial Euclidean space assigns strictly
between zero and one probability to the closed unit ball. Conditioning
on the ball gives a bounded likelihood with a strictly positive L¹
distance from one.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open Metric
variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {s : Set Z}

def conditioned (m : Measure Z) (s : Set Z) := s.indicator (fun _ => (m.real s)⁻¹)

theorem conditioned_bound (m : Measure Z) (s : Set Z) :
    ∃ C, ∀ z, conditioned m s z ≤ C := by
  refine ⟨(m.real s)⁻¹,fun z => ?_⟩
  rw [conditioned,indicator]
  split <;> simp [measureReal_nonneg]

theorem conditioned_zero (m : Measure Z) {z : Z} (hz : z ∉ s) : conditioned m s z = 0 :=
  indicator_of_notMem hz _

variable [IsProbabilityMeasure m]

theorem conditioned_density (hs : MeasurableSet s) (hu : 0 < m s) :
    Density m (conditioned m s) := by
  refine ⟨measurable_const.indicator hs,fun z => ?_,?_⟩
  · rw [conditioned,indicator]
    split <;> simp [measureReal_nonneg]
  · unfold conditioned
    rw [integral_indicator_const _ hs,smul_eq_mul]
    exact mul_inv_cancel₀ (ENNReal.toReal_pos hu.ne' (measure_ne_top m s)).ne'

theorem conditioned_error (hs : MeasurableSet s) (hu : m s < 1) :
    0 < eLpNorm (fun z => conditioned m s z - 1) 1 m := by
  have hm : Measurable (conditioned m s) := measurable_const.indicator hs
  apply pos_iff_ne_zero.mpr
  intro h
  have he := (eLpNorm_eq_zero_iff (hm.sub_const 1).aestronglyMeasurable one_ne_zero).mp h
  have hn : m sᶜ = 0 := measure_mono_null (fun z hz => by
    change ¬conditioned m s z - 1 = 0
    rw [conditioned_zero m hz]; norm_num) (ae_iff.mp he)
  rw [prob_compl_eq_one_sub hs] at hn
  exact (tsub_pos_iff_lt.mpr hu).ne' hn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem model_ball :
    0 < lawOfDensity μ (model μ) (closedBall 0 1) ∧
      lawOfDensity μ (model μ) (closedBall 0 1) < 1 := by
  haveI := (model_density μ).probability
  let G : Split.Weighting μ := ⟨model μ,(model_density μ).measurable,model_pos μ⟩
  have hpos (s : Set E) (hs : IsOpen s) (hn : s.Nonempty) :
      0 < lawOfDensity μ (model μ) s := by
    apply pos_iff_ne_zero.mpr
    intro he
    have h : ∀ᵐ x ∂G.base, x ∉ s := by rw [ae_iff]; simpa using he
    rw [G.ae_eq,ae_iff] at h
    exact (hs.measure_pos μ hn).ne' (by simpa using h)
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ E 1
  have hu := hpos (closedBall 0 1)ᶜ isClosed_closedBall.isOpen_compl
    ⟨x,by simpa [mem_closedBall] using hx⟩
  rw [prob_compl_eq_one_sub isClosed_closedBall.measurableSet,tsub_pos_iff_lt] at hu
  exact ⟨(hpos _ isOpen_ball ⟨0,mem_ball_self one_pos⟩).trans_le
    (measure_mono ball_subset_closedBall),hu⟩

end
end JabinWang.JFA.Examples
