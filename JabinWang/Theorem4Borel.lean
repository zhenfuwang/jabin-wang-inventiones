import JabinWang.BorelRowRate
import JabinWang.Partition

/-!
# Theorem 4 and the moment estimates with no separate row hypotheses
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : X → X → ℝ} {N : ℕ}

namespace BorelRows

/-- The choice of the universal constant in the article. Infinity is retained
until the comparison with one, including for an infinite moment rate. -/
noncomputable def gamma (μ : Measure X) (φ : X → X → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1600 ^ 2 + 36 * Real.exp 1 ^ 4) * rate μ φ ^ 2

theorem finite_rate (h : gamma μ φ < 1) : rate μ φ < ⊤ := by
  have hc : ENNReal.ofReal (1600 ^ 2 + 36 * Real.exp 1 ^ 4) ≠ 0 := by positivity
  apply lt_top_iff_ne_top.mpr
  intro ht
  rw [gamma, ht, ENNReal.top_pow (by norm_num), ENNReal.mul_top hc] at h
  exact not_lt_of_ge le_top h

theorem gamma_real (μ : Measure X) (φ : X → X → ℝ) :
    (gamma μ φ).toReal = theorem4Gamma (rate μ φ).toReal := by
  rw [gamma, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    theorem4Gamma]

theorem small (hγ : gamma μ φ < 1) : (gamma μ φ).toReal < 1 := by
  simpa using (ENNReal.toReal_lt_toReal (hγ.trans ENNReal.one_lt_top).ne
    ENNReal.one_ne_top).mpr hγ

/-- Recover the hypotheses of the general measurable-space statements.
The extended rate is evaluated before the passage to real numbers. -/
theorem row_data [StandardBorelSpace X] [IsFiniteMeasure μ]
    (hφ : Measurable (uncurry φ)) (hγ : gamma μ φ < 1) :
    (∀ᵐ x ∂μ, BddAbove (range fun z => |φ x z|)) ∧
    AEStronglyMeasurable (rowSup φ) μ ∧ rate μ φ = lpRate μ (rowSup φ) ∧
    lpRate μ (rowSup φ) < ⊤ ∧ theorem4Gamma (lpRate μ (rowSup φ)).toReal < 1 := by
  have hf := finite_rate hγ
  have hx := finite_ae hφ hf
  have he := rate_eq hx
  refine ⟨?_, measurable_rowSup hφ, he, he ▸ hf, ?_⟩
  · filter_upwards [hx] with x h
    exact ⟨rowSup φ x, forall_mem_range.mpr (bound h)⟩
  · rw [← he, ← gamma_real]
    exact small hγ

end BorelRows

open BorelRows

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

/-- Propositions 4 and 5 with the actual row supremum. The bound on the
rate need only be finite for the two estimates on individual moments. -/
theorem propositions4_5_borel (hφ : Measurable (uncurry φ)) (hc : DoubleCentered μ φ)
    (hf : rate μ φ < ⊤) (hN : 0 < N) (k : ℕ) :
    let M := (∫ x : Fin N → X, meanInteraction φ x ^ (2 * k) ∂(Measure.pi fun _ => μ)) /
      (2 * k).factorial
    M ≤ (6 * Real.exp 1 ^ 2 * (rate μ φ).toReal) ^ (2 * k) ∧
      M ≤ (1600 * (rate μ φ).toReal) ^ (2 * k) := by
  obtain ⟨hb, hlp⟩ := row_bounds hφ hf
  exact propositions4_5 hφ hc (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
    hb hlp ENNReal.toReal_nonneg hN k

/-- Equations (24) and (25) on a standard Borel space. The two cancellations
and a single smallness inequality suffice for a Borel kernel. The conclusion
includes integrability so that the real integral cannot vanish by default. -/
theorem theorem4_borel (hφ : Measurable (uncurry φ)) (hc : DoubleCentered μ φ)
    (hγ : gamma μ φ < 1) (hN : 0 < N) :
    let W := fun x : Fin N → X => Real.exp ((1 / (N : ℝ)) * ∑ i, ∑ j, φ (x i) (x j))
    Integrable W (Measure.pi fun _ => μ) ∧
      (∫ x, W x ∂(Measure.pi fun _ => μ)) ≤ 2 / (1 - (gamma μ φ).toReal) := by
  obtain ⟨hb, hlp⟩ := row_bounds hφ (finite_rate hγ)
  have h : (4 * Real.exp 1 ^ 2 * (rate μ φ).toReal) ^ 2 ≤ (gamma μ φ).toReal := by
    rw [gamma_real]
    exact theorem4Gamma_dominates _
  simpa only [meanInteraction, pairSum, div_eq_inv_mul, mul_one] using
    theorem4_of_envelope hφ hc (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
      hb hlp ENNReal.toReal_nonneg hN h (BorelRows.small hγ)

end JabinWang
