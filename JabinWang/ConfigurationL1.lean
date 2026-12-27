import JabinWang.GradientSlab

/-!
# Space-time L¹ error of the observed density

A uniform slice estimate outside a null set yields an integrated estimate
with exactly the interval length as factor. The original functions may
have arbitrary values on exceptional times.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d k N : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {t B : ℝ}

theorem time_integral_const (ht : 0 ≤ t) (b : ℝ) : (∫ _ in Ioc 0 t, b) = t * b := by
  rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal ht]

theorem ProbabilityData.integral_eq_time (h : ProbabilityData ρ t) (ht : 0 ≤ t) :
    (∫ z, ρ z.1 z.2 ∂configurationMeasure (torusVolume d) N t) = t := by
  refine (integral_prod _ h.integrable).trans ?_
  refine Eq.trans (integral_congr_ae ?_) ((time_integral_const ht 1).trans (mul_one _))
  rw [restrict_Ioc_eq_restrict_Icc]
  exact h.probability.mono fun _ hx => hx.2

theorem ProbabilityData.l1_integral_le (h : ProbabilityData ρ t) (hq : ProbabilityData q t)
    (ht : 0 ≤ t) (hB : 0 ≤ B) (hu : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      eLpNorm (ρ s - q s) 1 (Measure.pi fun _ => torusVolume d) ≤ ENNReal.ofReal B) :
    (∫ z, ‖ρ z.1 z.2 - q z.1 z.2‖ ∂configurationMeasure (torusVolume d) N t) ≤ t * B := by
  have hi := (h.integrable.sub hq.integrable).norm
  refine (integral_prod _ hi).trans_le ((integral_mono_ae hi.integral_prod_left
    (integrable_const B) ?_).trans_eq (time_integral_const ht B))
  rw [restrict_Ioc_eq_restrict_Icc]
  filter_upwards [hu, h.probability, hq.probability] with s hs hp hp'
  have ha := (integrable_of_integral_eq_one hp.2).sub (integrable_of_integral_eq_one hp'.2)
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm ha] at hs
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hs

theorem marginal_l1_ae {r : ℝ → Cell d → ℝ} (a : Fin k ↪ Fin N)
    (hu : essentialMarginalError k ρ r t ≤ ENNReal.ofReal B) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      eLpNorm (marginalFlow (torusVolume d) a ρ s - productDensity k (r s)) 1
        (Measure.pi fun _ => torusVolume d) ≤ ENNReal.ofReal B := by
  filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (Icc 0 t))
    (fun s => marginalError (torusVolume d) k (ρ s) (r s))] with s hs
  exact (marginal_le_error a).trans (hs.trans hu)

end JabinWang
