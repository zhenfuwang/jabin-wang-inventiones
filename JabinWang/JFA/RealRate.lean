import JabinWang.JFA.ScoreMoments
import JabinWang.MomentExponent

/-!
# The supremum over real orders in Section 1.4

Integer moments suffice in the Taylor series. The supremum in the
hypothesis of Theorem 3 ranges over all finite real orders at least one.
-/

namespace JabinWang.JFA

open MeasureTheory
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {g : Z → ℝ} {δ θ A : ℝ}

theorem rate_le_of_growth (hl : LpGrowth μ g A) (ha : 0 ≤ A) :
    lpRate μ g ≤ ENNReal.ofReal (2 * A) := by
  refine iSup_le fun p => ?_
  have hp : 1 ≤ p.val := p.property
  have hp' : 0 < p.val := zero_lt_one.trans_le hp
  obtain ⟨hi,hb⟩ := hl.real_exponent ha hp
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top,
    mul_comm, ← ENNReal.ofReal_mul hp'.le]
  exact (ENNReal.ofReal_toReal hi.eLpNorm_ne_top).symm.trans_le
    (ENNReal.ofReal_le_ofReal hb)

theorem ExponentialBound.rate_le (h : ExponentialBound μ g δ θ) :
    lpRate μ g ≤ ENNReal.ofReal (2 * slope δ θ) :=
  rate_le_of_growth h.growth (slope_pos h.positive h.one_le).le

/-- Every positive scale below the reciprocal Taylor threshold is allowed. -/
theorem exponential_of_rate (hm : Measurable g) (hg : ∀ z, 0 ≤ g z)
    (hf : lpRate μ g < ⊤) (hd : 0 < δ)
    (hr : δ * (Real.exp 1 * (lpRate μ g).toReal) < 1) :
    ExponentialBound μ g δ (1 - δ * (Real.exp 1 * (lpRate μ g).toReal))⁻¹ := by
  obtain ⟨hi,hb⟩ := (lpGrowth_of_rate hm.aestronglyMeasurable hf).integrable_exp_le
    hm hg ENNReal.toReal_nonneg hd.le hr
  exact ⟨hd,hm,hg,hi,hb⟩

/-- Equivalence of (1.8) and the finiteness assumption in Theorem 3. -/
theorem exponential_iff_rate (hm : Measurable g) (hg : ∀ z, 0 ≤ g z) :
    (∃ δ θ, ExponentialBound μ g δ θ) ↔ lpRate μ g < ⊤ := by
  constructor
  · rintro ⟨δ,θ,h⟩
    exact h.rate_le.trans_lt ENNReal.ofReal_lt_top
  · intro hf
    exact (exponential_iff_growth hm hg).mpr
      ⟨_,ENNReal.toReal_nonneg,lpGrowth_of_rate hm.aestronglyMeasurable hf⟩

end JabinWang.JFA
