import JabinWang.PeriodicBudget
import JabinWang.GradientSlab

/-!
# Recovering the Fisher bounds from the weak gradient of a particle law
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

noncomputable def axisDensity (ρ : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E)
    (e : Fin d → E) (a : Axis N d) (z : SpaceTime N d) :=
  ⟪w a.1 z,e a.2⟫^2 / ρ z.1 z.2

noncomputable def axisCost (ρ : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E)
    (e : Fin d → E) (s : ℝ) (a : Axis N d) :=
  ∫ x, axisDensity ρ w e a (s,x) ∂base N d

theorem axis_integrable (h : GradientSlab ρ w e T) (he : Orthonormal ℝ e) (a : Axis N d) :
    Integrable (axisDensity ρ w e a) ((volume.restrict (Ioc 0 T)).prod (base N d)) := by
  have hm := ((h.fisher.measurable a.1).inner (𝕜 := ℝ)
    (aestronglyMeasurable_const (b := e a.2))).aemeasurable
  refine (h.fisher.fisher a.1).mono' (((hm.pow_const 2).div
    h.probability.measurable.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [h.probability.nonneg_prefix le_rfl] with z hz
  unfold axisDensity
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hz)]
  apply div_le_div_of_nonneg_right _ hz
  have hv := norm_inner_le_norm (𝕜 := ℝ) (w a.1 z) (e a.2)
  rw [he.norm_eq_one,mul_one,Real.norm_eq_abs] at hv
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hv _)

/-- The vacuum condition is needed because real division assigns zero to
the formal quotient at zero density. -/
theorem axis_fisher (hj : JointGradient ρ w e t) (hp : ∀ᵐ x ∂base N d, 0 ≤ ρ t x)
    (hi : Integrable (ρ t) (base N d))
    (hw : Integrable (fun x => ⟪w a.1 (t,x),e a.2⟫) (base N d))
    (hv : ∀ᵐ x ∂base N d, ρ t x = 0 → w a.1 (t,x) = 0)
    (ha : Integrable (fun x => axisDensity ρ w e a (t,x)) (base N d)) :
    FisherBound (ρ t) a (axisCost ρ w e t a) := by
  intro g hg
  have hu := hj a.1 a.2 g hg
  change (∫ x, ρ t x * grad a g x ∂base N d) =
    -(∫ x, ⟪w a.1 (t,x),e a.2⟫ * g x ∂base N d) at hu
  rw [hu, neg_mul_neg,← integral_const_mul,
    ← integral_sub ((hg.weighted hw).const_mul 2) ((hg.pow 2).weighted hi)]
  apply integral_mono_ae (((hg.weighted hw).const_mul 2).sub ((hg.pow 2).weighted hi)) ha
  filter_upwards [hv,hp] with x hx hpx
  dsimp only [axisDensity,Pi.sub_apply]
  rcases hpx.eq_or_lt with hz | hz
  · simp [hx hz.symm,hz.symm]
  · rw [mul_left_comm]
    exact action_support hz _ _

theorem axis_bound (h : GradientSlab ρ w e T) (he : Orthonormal ℝ e) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ a, FisherBound (ρ t) a (axisCost ρ w e t a) := by
  refine ae_all_iff.mpr fun a => ?_
  have hi := h.fisher.integrable h.probability a.1
  have hw := hi.inner_const (𝕜 := ℝ) (e a.2)
  have hv := Measure.ae_ae_of_ae_prod (h.fisher.vacuum a.1)
  have ha := (axis_integrable h he a).prod_right_ae
  rw [restrict_Ioc_eq_restrict_Icc] at hv ha
  have hw' := hw.prod_right_ae
  rw [restrict_Ioc_eq_restrict_Icc] at hw'
  filter_upwards [h.slices,h.probability.probability,hw',hv,ha] with t hj hp hu hz hc
  exact axis_fisher hj hp.1 (integrable_of_integral_eq_one hp.2) hu hz hc

theorem axis_interval (h : GradientSlab ρ w e T) (he : Orthonormal ℝ e) (ht : 0 ≤ T) :
    IntervalIntegrable (fun t => ∑ a, axisCost ρ w e t a) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (integrable_finset_sum _ (fun a _ => (axis_integrable h he a).integral_prod_left))

/-- There is no factor of the spatial dimension in the Fisher cost.
The real orthonormal expansion gives equality in the sum over axes. -/
theorem axis_total (e : OrthonormalBasis (Fin d) ℝ E) (h : GradientSlab ρ w e T)
    (ht : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, ∑ a, axisCost ρ w e t a) =
      ∑ i, ∫ z, ‖w i z‖^2 / ρ z.1 z.2 ∂configurationMeasure (torusVolume d) N T := by
  have hi := axis_integrable h e.orthonormal
  have ha (a : Axis N d) :
      (∫ t in Ioc 0 T, axisCost ρ w e t a) =
        ∫ z, axisDensity ρ w e a z ∂configurationMeasure (torusVolume d) N T :=
    (integral_prod _ (hi a)).symm
  rw [intervalIntegral.integral_of_le ht,
    integral_finset_sum (f := fun a t => axisCost ρ w e t a) _
      (fun a _ => (hi a).integral_prod_left)]
  simp only [ha,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_finset_sum _ (fun j _ => hi (i,j))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [axisDensity,← Finset.sum_div]
  have hs : ∑ j, ⟪w i z,e j⟫^2 = ‖w i z‖^2 := by
    simpa only [real_inner_comm (w i z),Real.norm_eq_abs,sq_abs] using
      e.sum_sq_norm_inner_right (w i z)
  rw [hs]

end PeriodicFlow

end JabinWang
