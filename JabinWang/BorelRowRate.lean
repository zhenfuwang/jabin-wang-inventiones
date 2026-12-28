import JabinWang.BorelSupremum

/-!
# Recovering the real row bounds from a finite extended rate
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace BorelRows

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : X → X → ℝ}

/-- The entire expression inside the square in Theorem 4, before
multiplication by a universal constant. Unbounded rows remain visible. -/
noncomputable def rate (μ : Measure X) (φ : X → X → ℝ) : ℝ≥0∞ :=
  ⨆ p : Ici (1 : ℝ), eLpNorm (envelope φ) (ENNReal.ofReal p.val) μ / ENNReal.ofReal p.val

/-- The first absolute moment is included in the supremum. -/
theorem integral_le_rate (μ : Measure X) (φ : X → X → ℝ) :
    ∫⁻ x, envelope φ x ∂μ ≤ rate μ φ := by
  have h := le_iSup (fun p : Ici (1 : ℝ) =>
    eLpNorm (envelope φ) (ENNReal.ofReal p.val) μ / ENNReal.ofReal p.val)
      (⟨1, mem_Ici.mpr le_rfl⟩ : Ici (1 : ℝ))
  simpa only [ENNReal.ofReal_one, div_one, eLpNorm_one_eq_lintegral_enorm, enorm_eq_self]
    using h

omit [MeasurableSpace X] in
theorem bound {x : X} (hx : envelope φ x < ⊤) (z : X) :
    |φ x z| ≤ rowSup φ x := by
  have h := ENNReal.toReal_mono hx.ne (le_iSup (fun y => ‖φ x y‖ₑ) z)
  rw [← toReal_envelope]
  simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h

/-- The extended formulation agrees with the real one on every finite row. -/
theorem rate_eq (h : ∀ᵐ x ∂μ, envelope φ x < ⊤) :
    rate μ φ = lpRate μ (rowSup φ) := by
  have he : ∀ᵐ x ∂μ, ‖envelope φ x‖ₑ = ‖rowSup φ x‖ₑ := by
    filter_upwards [h] with x hx
    rw [enorm_eq_self, ← toReal_envelope, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  unfold rate lpRate
  exact iSup_congr fun _ => congrArg (· / _) (eLpNorm_congr_enorm_ae he)

variable [IsFiniteMeasure μ] [StandardBorelSpace X]

theorem finite_ae (hφ : Measurable (uncurry φ)) (h : rate μ φ < ⊤) :
    ∀ᵐ x ∂μ, envelope φ x < ⊤ :=
  ae_lt_top' (measurable_envelope hφ) ((integral_le_rate μ φ).trans_lt h).ne

theorem row_bounds (hφ : Measurable (uncurry φ)) (h : rate μ φ < ⊤) :
    (∀ᵐ x ∂μ, ∀ z, |φ x z| ≤ rowSup φ x) ∧
      LpGrowth μ (rowSup φ) (rate μ φ).toReal := by
  have hx := finite_ae hφ h
  refine ⟨hx.mono (fun _ ha => bound ha), ?_⟩
  rw [rate_eq hx] at h ⊢
  exact lpGrowth_of_rate (measurable_rowSup hφ) h

end BorelRows

end JabinWang
