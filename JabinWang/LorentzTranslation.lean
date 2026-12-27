import JabinWang.StrongLd

/-!
# Weak Lᵈ bounds for centered profiles

A constant shift increases the tail scale by at most the absolute
value of the shift on a probability space. Pullback along a
measure-preserving projection preserves the scale.
-/

namespace JabinWang.LorentzBound
open MeasureTheory Set Real

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {d : ℕ} {f : X → ℝ} {B A : ℝ}

theorem mono (h : LorentzBound μ d f B) (he : B ≤ A) : LorentzBound μ d f A := by
  refine ⟨h.pos.trans_le he, h.measurable, fun t ht => (h.tail t ht).trans ?_⟩
  exact pow_le_pow_left₀ (div_nonneg h.pos.le ht.le) (div_le_div_of_nonneg_right he ht.le) d

theorem comp (h : LorentzBound μ d f B) {g : Y → X} (hg : MeasurePreserving g ν μ) :
    LorentzBound ν d (f ∘ g) B := by
  refine ⟨h.pos, h.measurable.comp hg.measurable, fun t ht => ?_⟩
  have hm : MeasurableSet {x | t ≤ |f x|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp h.measurable)
  change ν.real (g ⁻¹' {x | t ≤ |f x|}) ≤ _
  rw [Measure.real, hg.measure_preimage hm.nullMeasurableSet]
  exact h.tail t ht

theorem sub_const [IsProbabilityMeasure μ] (h : LorentzBound μ d f B) (c : ℝ) :
    LorentzBound μ d (fun x => f x - c) (B + |c|) := by
  have hB := h.pos
  refine ⟨by positivity, h.measurable.sub measurable_const, fun t ht => ?_⟩
  rcases le_or_gt t (B + |c|) with he | he
  · exact ((measureReal_mono (subset_univ _)).trans_eq (measureReal_univ_eq_one (μ := μ))).trans
      (one_le_pow₀ ((one_le_div ht).mpr he))
  have hc : 0 < t - |c| := by linarith
  have hs : {x | t ≤ |f x - c|} ⊆ {x | t - |c| ≤ |f x|} := by
    intro x hx
    exact sub_le_iff_le_add.mpr ((show t ≤ |f x - c| from hx).trans (abs_sub _ _))
  refine ((measureReal_mono hs).trans (h.tail _ hc)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ hc ht]
  nlinarith [mul_le_mul_of_nonneg_right he.le (abs_nonneg c)]

end JabinWang.LorentzBound
