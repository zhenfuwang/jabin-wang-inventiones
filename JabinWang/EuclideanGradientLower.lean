import JabinWang.EuclideanSobolev

/-!
# Derivative lower bounds in three norms
-/

namespace JabinWang
open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p q g f : Cell d → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {j : Fin d} {t s L : ℝ}

theorem integral_jointVector_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : Fin k → X → E} (hu : ∀ i, Integrable (u i) μ) (hv : ∀ i, Integrable (v i) μ)
    (hk : 0 < k) (hl : ∀ i, L ≤ ∫ x, ‖u i x - v i x‖ ∂μ) :
    √k * L ≤ ∫ x, ‖jointVector u x - jointVector v x‖ ∂μ := by
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun x => ‖u i x - v i x‖) μ :=
    ((hu i).sub (hv i)).norm
  have hj := ((jointVector_integrable hu).sub (jointVector_integrable hv)).norm
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← integral_finset_sum _ hi]
    at hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √k)
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), ← integral_const_mul]
  refine hb.trans (integral_mono (integrable_finset_sum _ hi) (hj.const_mul _) fun x => ?_)
  have hx := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun _ : Fin k => (1:ℝ)) (fun i => ‖u i x - v i x‖)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, PiLp.norm_eq_of_L2, PiLp.sub_apply, jointVector, PiLp.toLp_apply] using hx

/-- The same coordinate lower bound implies three simultaneous estimates
for the maximum, Euclidean and summed norms. -/
theorem MarginalGradientEstimates.lower_bounds {c : ℝ}
    (h : MarginalGradientEstimates ρ w e r t c) (hk : 0 < k) (a : Fin k ↪ Fin N)
    (hl : ∀ i, L ≤ ∫ z, ‖marginalGradient (torusVolume d) a w i z -
      tensorGradient k e r i z‖ ∂configurationMeasure (torusVolume d) k t) :
    ENNReal.ofReal L ≤ marginalDerivativeError k w e r t ∧
    ENNReal.ofReal (√k * L) ≤ euclideanSobolevError k ρ w e r t ∧
    ENNReal.ofReal (k * L) ≤ marginalSobolevError k ρ w e r t := by
  let μ := configurationMeasure (torusVolume d) k t
  let u := marginalGradient (torusVolume d) a w
  let v := tensorGradient k e r
  have hu (i) : Integrable (u i) μ := ((h.marginal a).data i).gradient
  have hv (i) : Integrable (v i) μ := ((h.reference k).data i).gradient
  have hi (i) : ENNReal.ofReal L ≤ eLpNorm (u i - v i) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hu i).sub (hv i))]
    exact ENNReal.ofReal_le_ofReal (hl i)
  refine ⟨le_iSup₂_of_le a ⟨0,hk⟩ (hi _), le_iSup_of_le a ?_, le_iSup_of_le a ?_⟩
  · refine le_trans ?_ le_add_self
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
      ((jointVector_integrable hu).sub (jointVector_integrable hv))]
    exact ENNReal.ofReal_le_ofReal (integral_jointVector_lower hu hv hk hl)
  · have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact hb.trans le_add_self

end JabinWang
