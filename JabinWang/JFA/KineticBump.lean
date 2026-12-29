import JabinWang.JFA.Radial

/-!
# Scaled mollifiers for the kinetic equation

The integral of a first derivative costs at most a constant divided
by the inner radius. Normalization is with respect to any additive
Haar measure, including the product of time and phase volumes.
-/

namespace JabinWang.JFA
open MeasureTheory Measure Metric Filter Set
open scoped ContDiff Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r : ℝ}

/-- Inner radius r and outer radius 2r. -/
def bump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) : ContDiffBump (0:E) :=
  ⟨r,2*r,hr,by linarith⟩

theorem bump_scale (hr : 0 < r) (x : E) :
    bump E hr x = unitBump E (r⁻¹ • x) := by
  rw [ContDiffBump.apply,ContDiffBump.apply]
  simp only [bump,unitBump,mul_div_cancel_right₀ _ hr.ne',sub_zero,div_one,inv_one,one_smul]

theorem bump_deriv (hr : 0 < r) (x v : E) :
    fderiv ℝ (bump E hr : E → ℝ) x v =
      r⁻¹ * fderiv ℝ (unitBump E : E → ℝ) (r⁻¹ • x) v := by
  have hb : ContDiff ℝ ∞ (unitBump E : E → ℝ) := (unitBump E).contDiff
  have h := ((hb.differentiable (by simp) (r⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r⁻¹)).fderiv
  rw [show (bump E hr : E → ℝ) = (unitBump E : E → ℝ) ∘ (fun y => r⁻¹ • y)
    from funext (bump_scale hr)]
  rw [h]
  simp

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem ball_ratio (hr : 0 < r) (x : E) {K : ℝ} (hK : 0 < K) :
    1 / μ.real (closedBall (0:E) r) =
      K ^ Module.finrank ℝ E / μ.real (closedBall x (K * r)) := by
  rw [addHaar_real_closedBall μ _ hr.le,
    addHaar_real_closedBall μ _ (mul_pos hK hr).le, mul_pow, mul_assoc]
  exact (mul_div_mul_left (1:ℝ) _ (pow_pos hK (Module.finrank ℝ E)).ne').symm.trans
    (by rw [mul_one])

theorem bump_bound (hr : 0 < r) (x y : E) {K : ℝ} (hK : 0 < K) :
    |(bump E hr).normed μ y| ≤ K ^ Module.finrank ℝ E / μ.real (closedBall x (K * r)) := by
  rw [abs_of_nonneg ((bump E hr).nonneg_normed (μ := μ) _),← ball_ratio μ hr x hK]
  exact (bump E hr).normed_le_div_measure_closedBall_rIn μ _

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem normed_bump_deriv (hr : 0 < r) (x v : E) :
    fderiv ℝ ((bump E hr).normed μ) x v =
      (r⁻¹ * fderiv ℝ (unitBump E : E → ℝ) (r⁻¹ • x) v) /
        (∫ y, bump E hr y ∂μ) := by
  let b := bump E hr
  let I := ∫ y, b y ∂μ
  have hb : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  have he : b.normed μ = (fun y => I⁻¹ * b y) := by
    funext y
    rw [b.normed_def,div_eq_inv_mul]
  change fderiv ℝ (b.normed μ) x v = _
  rw [he, ((hb.differentiable (by simp) x).hasFDerivAt.const_mul I⁻¹).fderiv,
    ContinuousLinearMap.smul_apply,smul_eq_mul,div_eq_inv_mul,bump_deriv hr]

/-- A larger normalized bump controls the scaled derivative. -/
theorem bump_deriv_majorant : ∃ C ≥ 0, ∀ {r : ℝ} (hr : 0 < r) (x v : E),
    ‖r * fderiv ℝ ((bump E hr).normed μ) x v‖ ≤
      C * ‖v‖ * (bump E (mul_pos (by norm_num : (0:ℝ) < 2) hr)).normed μ x := by
  have hd : ContDiff ℝ ∞ (unitBump E : E → ℝ) := (unitBump E).contDiff
  obtain ⟨B,hB⟩ := ((unitBump E).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hd.continuous_fderiv (by simp))
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B * 4 ^ Module.finrank ℝ E,by positivity,?_⟩
  intro r hr x v
  let a := bump E hr
  let b := bump E (show 0 < 2*r by positivity)
  have ha : 0 < ∫ y, a y ∂μ := a.integral_pos
  have hbp : 0 < ∫ y, b y ∂μ := b.integral_pos
  by_cases hx : x ∈ closedBall (0:E) (2*r)
  · have hmass : (∫ y, b y ∂μ) ≤ 4 ^ Module.finrank ℝ E * (∫ y, a y ∂μ) := by
      refine (b.integral_le_measure_closedBall μ).trans ?_
      refine le_trans (b := 4 ^ Module.finrank ℝ E * μ.real (closedBall (0:E) r))
        ?_ (mul_le_mul_of_nonneg_left (a.measure_closedBall_le_integral μ) (by positivity))
      rw [show b.rOut = 4*r by change 2*(2*r) = _; ring,
        addHaar_real_closedBall μ _ (by positivity),addHaar_real_closedBall μ _ hr.le,
        mul_pow,mul_assoc]
    have he : b x = 1 := b.one_of_mem_closedBall hx
    change _ ≤ B * 4 ^ Module.finrank ℝ E * ‖v‖ * b.normed μ x
    rw [b.normed_def, he, normed_bump_deriv, ← mul_div_assoc,
      mul_inv_cancel_left₀ hr.ne',norm_div,Real.norm_of_nonneg ha.le]
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ ha hbp]
    have hnorm := ((fderiv ℝ (unitBump E : E → ℝ) (r⁻¹ • x)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    exact (mul_le_mul hnorm hmass hbp.le (by positivity)).trans_eq (by unfold a; ring)
  · have hh : x ∉ tsupport ((bump E hr).normed μ) := by
      rw [(bump E hr).tsupport_normed_eq]
      exact hx
    rw [fderiv_of_notMem_tsupport ℝ hh,ContinuousLinearMap.zero_apply,mul_zero,norm_zero]
    exact mul_nonneg (by positivity) (b.nonneg_normed (μ := μ) _)

end
end JabinWang.JFA
