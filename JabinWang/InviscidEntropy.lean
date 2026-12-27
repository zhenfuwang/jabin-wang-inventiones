import JabinWang.InviscidEnergy
import JabinWang.InviscidLog

/-!
# Time integrability without a positive lower viscosity

Almost everywhere dissipation and the two bounded divergences control
the absolute entropy by (15). The logarithmic reference observation
is independently bounded. These estimates imply integrability of the
relative entropy on the whole time interval.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Real
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ} {t s B L τ : ℝ}

/-- The probability and dissipation conditions of Definition 2. -/
structure EnergyPath (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (f D : Cell d → ℝ) (τ t : ℝ) : Prop
    extends ProbabilityData ρ t where
  dissipation : ∀ᵐ s ∂volume.restrict (Icc 0 t), FunctionDissipation ρ w f D τ s

namespace EnergyPath

theorem endpoints (h : EnergyPath ρ w f D τ t) (hr : LogPath r t B)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      EntropyEndpoint (jointVolume N d) (ρ s) (productDensity N (r s)) := by
  filter_upwards [h.probability, h.dissipation, ae_restrict_mem measurableSet_Icc] with s hp hd hs
  exact hr.endpoint hs hp.1 hp.2 (hd.finite h0).1

variable [InnerProductSpace ℝ E] {e : Fin d → E} {F : Cell d → E}

theorem estimate15 (h : EnergyPath ρ w f D τ t) (hτ : 0 ≤ τ)
    (hF : BoundedDivergence F f e) (hm : Measurable D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      absoluteKL (jointVolume N d) (ρ s) + ENNReal.ofReal τ * totalFisher ρ w s ≤
      absoluteKL (jointVolume N d) (ρ 0) + ENNReal.ofReal (N * s * (divergenceSize f + L)) := by
  filter_upwards [h.dissipation, ae_restrict_mem measurableSet_Icc] with s hd hs
  exact hd.energy h.toProbabilityData hs hτ hF hm hb hz

theorem entropy (h : EnergyPath ρ w f D τ t) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hF : BoundedDivergence F f e) (hm : Measurable D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) (hr : LogPath r t B)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    IntervalIntegrable (fun q => particleEntropy (torusVolume d) (ρ q) (r q)) volume 0 t := by
  let S (q : ℝ) := logPairing (jointVolume N d) (ρ q) (ρ q)
  have hS : StronglyMeasurable S :=
    (h.measurable.mul h.measurable.log).stronglyMeasurable.integral_prod_right'
  let C := (absoluteKL (jointVolume N d) (ρ 0)).toReal + N * t * (divergenceSize f + L)
  have hA : IntegrableOn S (Icc 0 t) volume := by
    refine (integrable_const C).mono' hS.aestronglyMeasurable ?_
    filter_upwards [h.probability, h.dissipation, ae_restrict_mem measurableSet_Icc] with q hp hd hq
    have he := hd.real_bound h.toProbabilityData hq hτ hF hm hb hz h0
    have hdv := (totalDiv_integral h.toProbabilityData hq hF hm hb hz).2.2
    have hs : S q = (absoluteKL (jointVolume N d) (ρ q)).toReal :=
      (absoluteKL_formula hp.1 hp.2).2.symm
    have hL := (abs_nonneg _).trans (hb 0)
    have hf : 0 ≤ divergenceSize f := ENNReal.toReal_nonneg
    rw [hs, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    dsimp only at he
    refine (le_add_of_nonneg_right (mul_nonneg hτ ENNReal.toReal_nonneg)).trans (he.trans ?_)
    rw [sub_eq_add_neg]
    exact add_le_add_left ((neg_le_abs _).trans (hdv.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2 (Nat.cast_nonneg N))
        (add_nonneg hf hL)))) _
  have hQ : IntegrableOn (observation ρ (logarithm r)) (Icc 0 t) volume := by
    refine (integrable_const (N * B)).mono'
      (hr.observation_measurable h.measurable).aestronglyMeasurable ?_
    filter_upwards [h.probability, ae_restrict_mem measurableSet_Icc] with q hp hq
    exact hr.observation_bound hq hp.1 hp.2
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  refine ((hA.sub hQ).div_const (N : ℝ)).congr ?_
  filter_upwards [h.endpoints hr h0, ae_restrict_mem measurableSet_Icc] with q he hq
  exact (hr.split hq he).symm

end EnergyPath
end JabinWang.Inviscid
