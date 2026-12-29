import JabinWang.JFA.ReferenceMass
import JabinWang.JFA.PolynomialScore

/-!
# Exponential and pointwise logarithmic derivative bounds

The full bound at every time implies the velocity-only hypothesis
used by the comparison and propagation of chaos theorems.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
    {ν : Measure (Phase V)} {X G : Phase V → V}
open scoped RealInnerProductSpace
variable (h : EnergyPath μ W p q τ T L A δ θ)

namespace EnergyPath
include h

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem exponential_at {t : ℝ} (ht : t ∈ Icc 0 T) (hg : Measurable g)
    (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ ‖fderiv ℝ (q t) z‖ / q t z) :
    ExponentialBound (laws μ q t) g δ θ := by
  have hp := (h.regular t).toDensity
  have he := h.energy t ht
  have hi z : q t z * Real.exp (δ * g z) ≤ Split.energy δ (q t) z := by
    rw [Split.energy,expCost,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb z) he.positive.le)) (hp.nonneg z)
  have hj : Integrable (fun z => q t z * Real.exp (δ * g z)) μ := by
    refine he.integrable.mono' (hp.measurable.mul
      (measurable_const.mul hg).exp).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg z) (Real.exp_pos _).le)]
    exact hi z
  refine ⟨he.positive,hg,hn,(hp.weighted _).mpr hj,?_⟩
  rw [laws,hp.integral]
  exact (integral_mono hj he.integrable hi).trans he.bound

theorem full_exponential (t : ℝ) (ht : t ∈ Icc 0 T) :
    ExponentialBound (laws μ q t) (scoreSize (q t) (fun z => positionGradient q (t,z))
      (fun z => velocityGradient q (velocityScore q) (t,z))) δ θ := by
  have he := funext (h.length t)
  rw [he]
  exact h.exponential_at ht ((measurable_fderiv ℝ _).norm.div (h.regular t).measurable)
    (fun z => div_nonneg (norm_nonneg (fderiv ℝ (q t) z)) ((h.regular t).nonneg z)) (fun _ => le_rfl)

theorem exponential : ScoreBound μ q (velocityScore q) δ θ T := by
  refine ⟨h.scale.1,h.scale.2,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact h.exponential_at ht (h.score_measurable.of_uncurry_left.norm)
    (fun _ => norm_nonneg _) (h.velocity_le t)

omit [BorelSpace V] in
theorem relative_score_at {F : ℝ} (hF : 0 ≤ F) (t : ℝ)
    (hr : RelativeBound μ (q t) (phaseMoment (k/2)) F) :
    ∀ᵐ z ∂μ, scoreSize (q t) (fun y => positionGradient q (t,y))
        (fun y => velocityGradient q (velocityScore q) (t,y)) z ≤
      F * (1 + ‖z.1‖^k + ‖z.2‖^k) := by
  filter_upwards [hr] with z hz
  have hu : phaseMoment (k/2) z = 1 + ‖z.1‖^k + ‖z.2‖^k := by
    rw [phaseMoment,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [h.length,← hu]
  rcases ((h.regular t).nonneg z).eq_or_lt with he|he
  · rw [← he,div_zero]
    exact mul_nonneg hF (phaseMoment_pos _ _).le
  exact (div_le_iff₀' he).mpr hz

theorem polynomial_score [SigmaFinite μ] {F : ℝ}
    (hr : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂μ, scoreSize (q t) (fun y => positionGradient q (t,y))
        (fun y => velocityGradient q (velocityScore q) (t,y)) z ≤
      F * (1 + ‖z.1‖^k + ‖z.2‖^k)) :
    PolynomialScore μ (velocityScore q) k F T := by
  have hm : Measurable (fun w : Point V => F * (1 + ‖w.2.1‖^k + ‖w.2.2‖^k)) := by fun_prop
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le h.score_measurable.norm hm)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  filter_upwards [hr t ht] with z hz
  rw [h.length] at hz
  exact (h.velocity_le t z).trans hz

end EnergyPath

end
end JabinWang.JFA.Split
