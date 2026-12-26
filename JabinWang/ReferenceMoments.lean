import JabinWang.TorusLogMoments

/-!
# Exponential moments of the logarithmic derivatives

Dividing by a density bounded below preserves a local exponential moment
at a smaller rate. The quadratic gradient term in the log Hessian is
bounded and therefore contributes only a constant factor to the moment.
-/

namespace JabinWang
open MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ} {f g : ℝ × Cell d → ℝ}

/-- A local exponential moment also controls the first absolute moment. -/
theorem HasLocalExpMoment.locallyIntegrable (hf : HasLocalExpMoment f) :
    LocallyIntegrable f (cellTimeVolume d) := by
  obtain ⟨hm, a, ha, hi⟩ := hf
  refine (hi.smul a⁻¹).mono hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (inv_pos.mpr ha).le
    (Real.exp_pos _).le), Real.norm_eq_abs, le_inv_mul_iff₀ ha]
  linarith only [Real.add_one_le_exp (a * |f z|)]

/-- Scaling the tilt absorbs a strictly positive lower bound on the denominator. -/
theorem HasLocalExpMoment.div_of_pos (hf : HasLocalExpMoment f) (hg : Measurable g)
    {c : ℝ} (hc : 0 < c) (hb : ∀ z, c ≤ g z) :
    HasLocalExpMoment (fun z => f z / g z) := by
  obtain ⟨hm, a, ha, hi⟩ := hf
  have h := hm.div hg
  refine ⟨h, a * c, mul_pos ha hc, hi.mono
    (measurable_const.mul (continuous_abs.measurable.comp h)).exp.aestronglyMeasurable ?_⟩
  filter_upwards with z
  have hz := hc.trans_le (hb z)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp, mul_assoc, abs_div, abs_of_pos hz]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [← mul_div_assoc, div_le_iff₀ hz, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)

/-- A bounded correction leaves the exponential rate unchanged. -/
theorem HasLocalExpMoment.sub_of_bound (hf : HasLocalExpMoment f) (hg : Measurable g)
    {B : ℝ} (hb : ∀ z, ‖g z‖ ≤ B) : HasLocalExpMoment (fun z => f z - g z) := by
  obtain ⟨hm, a, ha, hi⟩ := hf
  have h := hm.sub hg
  refine ⟨h, a, ha, (hi.smul (Real.exp (a * B))).mono
    (measurable_const.mul (continuous_abs.measurable.comp h)).exp.aestronglyMeasurable ?_⟩
  filter_upwards with z
  rw [Pi.smul_apply, smul_eq_mul, mul_comm (Real.exp (a * B)), ← Real.exp_add,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp, ← mul_add, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left (hb z) _)) ha.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Regularity and derivative bounds on the reference density itself,
before taking its logarithm on the periodic cover. -/
structure TorusReferenceMoments (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (R : ReferenceEquation (Cell d) E) : Prop where
  derivatives : PeriodicDerivatives (Function.uncurry r) (Function.uncurry R.dt)
    (fun j z => (P z.1).grad j z.2) (fun k z => (P z.1).hess k z.2)
  positive : ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ × Cell d, c ≤ r z.1 z.2
  bounded : ∃ C : ℝ, ∀ z : ℝ × Cell d, r z.1 z.2 ≤ C
  gradient : ∃ B : ℝ, ∀ j (z : ℝ × Cell d), ‖(P z.1).grad j z.2‖ ≤ B
  measurable_grad : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2)
  time : HasLocalExpMoment (Function.uncurry R.dt)
  hessian : ∀ k, HasLocalExpMoment (fun z : ℝ × Cell d => (P z.1).hess k z.2)

variable {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E} {e : Fin d → E}

/-- The orthonormal expansion reduces the quadratic correction to a product
of two scalar components of the logarithmic gradient. -/
theorem logHessian_eq_components (he : Orthonormal ℝ e) (k : Fin (d * d)) (z : ℝ × Cell d) :
    (ParticleTest.logData r P e R).hessian k z =
      (P z.1).hess k z.2 / r z.1 z.2 -
        logComponent r P (finProdFinEquiv.symm k).2 z *
          logComponent r P (finProdFinEquiv.symm k).1 z := by
  simp [ParticleTest.logData, logComponent, sum_inner, real_inner_smul_left,
    orthonormal_iff_ite.mp he]

namespace TorusReferenceMoments

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem log_bounded (h : TorusReferenceMoments r P R) :
    ∃ C, ∀ z : ℝ × Cell d, ‖Real.log (r z.1 z.2)‖ ≤ C := by
  obtain ⟨c, hc, hlo⟩ := h.positive
  obtain ⟨C, hhi⟩ := h.bounded
  refine ⟨max (-Real.log c) (Real.log C), fun z => ?_⟩
  rw [Real.norm_eq_abs, abs_le, neg_le]
  exact ⟨(neg_le_neg (Real.log_le_log hc (hlo z))).trans (le_max_left _ _),
    (Real.log_le_log (hc.trans_le (hlo z)) (hhi z)).trans (le_max_right _ _)⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem log_gradient (h : TorusReferenceMoments r P R) :
    ∃ B, ∀ j z, ‖logComponent r P j z‖ ≤ B := by
  obtain ⟨c, hc, hlo⟩ := h.positive
  obtain ⟨B, hB⟩ := h.gradient
  refine ⟨B / c, fun j z => ?_⟩
  rw [logComponent, norm_div, Real.norm_of_nonneg (hc.trans_le (hlo z)).le]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hc (hlo z)).trans
    (div_le_div_of_nonneg_right (hB j z) hc.le)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem measurable_log_gradient (h : TorusReferenceMoments r P R) (j : Fin d) :
    Measurable (logComponent r P j) :=
  (h.measurable_grad j).div h.derivatives.continuous.measurable

theorem log_time (h : TorusReferenceMoments r P R) (e : Fin d → E) :
    HasLocalExpMoment (ParticleTest.logData r P e R).dt := by
  obtain ⟨c, hc, hlo⟩ := h.positive
  exact h.time.div_of_pos h.derivatives.continuous.measurable hc hlo

theorem log_hessian (h : TorusReferenceMoments r P R) (he : Orthonormal ℝ e)
    (k : Fin (d * d)) : HasLocalExpMoment ((ParticleTest.logData r P e R).hessian k) := by
  obtain ⟨c, hc, hlo⟩ := h.positive
  obtain ⟨B, hB⟩ := h.log_gradient
  rw [show (ParticleTest.logData r P e R).hessian k = _ from
    funext (logHessian_eq_components (r := r) (P := P) (R := R) he k)]
  refine ((h.hessian k).div_of_pos h.derivatives.continuous.measurable hc hlo).sub_of_bound
    ((h.measurable_log_gradient _).mul (h.measurable_log_gradient _)) (B := B * B) ?_
  intro z
  rw [norm_mul]
  exact mul_le_mul (hB _ z) (hB _ z) (norm_nonneg _) ((norm_nonneg _).trans (hB (finProdFinEquiv.symm k).2 z))

/-- With the weak chain rule, moments of the density derivatives give
all the weighted smoothing hypotheses on the logarithmic test. -/
theorem toLog (h : TorusReferenceMoments r P R) (he : Orthonormal ℝ e)
    (hd : PeriodicDerivatives (fun z => Real.log (r z.1 z.2))
      (ParticleTest.logData r P e R).dt (logComponent r P) (ParticleTest.logData r P e R).hessian) :
    TorusLogMoments r P e R :=
  ⟨hd, h.log_bounded, h.log_gradient, h.log_time e, h.log_hessian he⟩

end TorusReferenceMoments
end JabinWang
