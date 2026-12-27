import JabinWang.ScoreBound
import JabinWang.GradientProjection

/-!
# Relative Fisher information of one particle coordinate

Integrate the score discrepancy against the density in the original
volume measure. These integrals add up to the normalized information
in the entropy estimate, even if the input density is modified on a
null set of times.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w u : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {r : ℝ → Cell d → ℝ} {t c M : ℝ}

noncomputable def coordinateCost (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r : ℝ → Cell d → ℝ) (i : Fin N) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  fisherCost (ρ z.1 z.2) (w i z) (canonicalScore N e r i z)

noncomputable def coordinateInformation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r : ℝ → Cell d → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  ∫ z, coordinateCost ρ w e r i z ∂configurationMeasure (torusVolume d) N t

theorem coordinateInformation_nonneg (hp : ProbabilityData ρ t)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r : ℝ → Cell d → ℝ) (i : Fin N) : 0 ≤ coordinateInformation ρ w e r t i :=
  integral_nonneg_of_ae ((hp.nonneg_prefix le_rfl).mono fun _ hz => fisherCost_nonneg hz _ _)

theorem fisherIntegral_coordinates (hp : ProbabilityData ρ t)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (r : ℝ → Cell d → ℝ) :
    fisherIntegral ρ w e r t = (∑ i, coordinateInformation ρ w e r t i) / N := by
  refine congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
  have hmeas : Measurable (fun z : ℝ × (Fin N → Cell d) => ρ z.1 z.2) := hp.measurable
  rw [particleLaw, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hp.nonneg_prefix le_rfl] with z hz
  simp only [ENNReal.toReal_ofReal hz, smul_eq_mul, coordinateCost, fisherCost,
    Pi.sub_apply, densityScore]

theorem fisherCost_bound {a L : ℝ} (ha : 0 ≤ a) (v b : E) (hb : ‖b‖ ≤ L) :
    fisherCost a v b ≤ 2 * (‖v‖ ^ 2 / a + a * L ^ 2) := by
  rw [← fisherCost_zero a v, fisherCost, fisherCost, sub_zero]
  have hu := (norm_sub_le (a⁻¹ • v) b).trans (add_le_add le_rfl hb)
  have hv := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hsq : ‖a⁻¹ • v - b‖ ^ 2 ≤ 2 * (‖a⁻¹ • v‖ ^ 2 + L ^ 2) := by
    nlinarith only [hv, sq_nonneg (‖a⁻¹ • v‖ - L)]
  exact (mul_le_mul_of_nonneg_left hsq ha).trans_eq (by ring)

theorem GradientSlab.cost_integrable_of_score (h : GradientSlab ρ w e t) (he : Orthonormal ℝ e)
    (hc : 0 < c) (hs : ScoreSlab r t c M) (i : Fin N) :
    Integrable (coordinateCost ρ w e r i) (configurationMeasure (torusVolume d) N t) := by
  let L := (d : ℝ) * (M / c)
  have hi := ((h.fisher.fisher i).add (h.probability.integrable.mul_const (L ^ 2))).const_mul (2 : ℝ)
  refine hi.mono' ((h.data i).cost_measurable
    (canonicalScore_stronglyMeasurable e hs.measurable i).aestronglyMeasurable) ?_
  filter_upwards [h.probability.nonneg_prefix le_rfl, hs.bound he hc i]
    with z hz hb
  rw [coordinateCost, Real.norm_of_nonneg (fisherCost_nonneg hz _ _)]
  exact fisherCost_bound hz _ _ hb

theorem GradientSlab.cost_integrable (h : GradientSlab ρ w e t) (he : Orthonormal ℝ e)
    (hc : 0 < c) (hs : SobolevSlab r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (hM : 0 ≤ M) (i : Fin N) :
    Integrable (coordinateCost ρ w e r i) (configurationMeasure (torusVolume d) N t) :=
  GradientSlab.cost_integrable_of_score h he hc (hs.score hM) i

theorem coordinateInformation_congr {i : Fin N}
    (hρ : Function.uncurry ρ =ᵐ[configurationMeasure (torusVolume d) N t] Function.uncurry q)
    (hw : w i =ᵐ[configurationMeasure (torusVolume d) N t] u i)
    (e : Fin d → E) (r : ℝ → Cell d → ℝ) :
    coordinateInformation ρ w e r t i = coordinateInformation q u e r t i := by
  apply integral_congr_ae
  filter_upwards [hρ, hw] with z hz he
  simp only [Function.uncurry] at hz
  simp only [coordinateCost, hz, he]

end JabinWang
