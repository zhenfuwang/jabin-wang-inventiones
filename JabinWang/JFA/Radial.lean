import JabinWang.JFA.VelocityCutoff
import JabinWang.JFA.Sites

/-!
# A compact exhaustion adapted to drifts of linear growth

The derivatives are bounded by a constant divided by one plus the norm,
uniformly in the cutoff radius. This removes boundary terms without
assuming any velocity moments.
-/

namespace JabinWang.JFA
open MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def unitBump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩

def radial (n : ℕ) (x : E) := unitBump E (level n • x)

theorem radial_smooth (n : ℕ) : ContDiff ℝ ∞ (radial n : E → ℝ) :=
  (unitBump E).contDiff.comp (contDiff_const.smul contDiff_id)

theorem radial_compact (n : ℕ) : HasCompactSupport (radial n : E → ℝ) :=
  (unitBump E).hasCompactSupport.comp_smul (level_pos n).ne'

theorem radial_mem (n : ℕ) (x : E) : radial n x ∈ Icc (0:ℝ) 1 :=
  ⟨(unitBump E).nonneg,(unitBump E).le_one⟩

theorem radial_deriv (n : ℕ) (x v : E) :
    fderiv ℝ (radial n) x v =
      level n * fderiv ℝ (unitBump E : E → ℝ) (level n • x) v := by
  have hb : ContDiff ℝ ∞ (unitBump E : E → ℝ) := (unitBump E).contDiff
  have h := ((hb.differentiable (by simp)
    (level n • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (level n))).fderiv
  change fderiv ℝ (radial n) x = _ at h
  rw [h]
  simp

theorem radial_eventually (x : E) :
    ∀ᶠ n in atTop, radial n =ᶠ[𝓝 x] (1 : E → ℝ) := by
  have hx : Tendsto (fun n => level n • x) atTop (𝓝 0) := by
    simpa using level_limit.smul_const x
  filter_upwards [hx.eventually (Metric.ball_mem_nhds (0:E) (unitBump E).rIn_pos)]
    with n hn
  exact ((unitBump E).eventuallyEq_one_of_mem_ball hn).comp_tendsto
    (continuous_const.smul continuous_id).continuousAt

theorem radial_limit (x : E) : Tendsto (fun n => radial n x) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((radial_eventually x).mono fun _ hn => hn.eq_of_nhds.symm)

theorem radial_deriv_limit (x v : E) :
    Tendsto (fun n => fderiv ℝ (radial n) x v) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [radial_eventually x] with n hn
  rw [hn.fderiv_eq]
  simp

theorem radial_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ C : ℝ, 0 ≤ C ∧ ∀ n (x v : E),
      ‖fderiv ℝ (radial n) x v‖ ≤ C * (‖v‖ / (1 + ‖x‖)) := by
  let b := unitBump E
  have hd : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  obtain ⟨B,hB⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hd.continuous_fderiv (by simp))
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨3 * B,by positivity,fun n x v => ?_⟩
  rw [radial_deriv]
  by_cases hx : level n • x ∈ tsupport (b : E → ℝ)
  · rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (level_pos n).le] at hx
    change level n * ‖x‖ ≤ 2 at hx
    have h3 : level n * (1 + ‖x‖) ≤ 3 := by linarith [level_le_one n]
    rw [norm_mul, Real.norm_of_nonneg (level_pos n).le]
    refine (mul_le_mul_of_nonneg_left (((fderiv ℝ (b : E → ℝ) (level n • x)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))) (level_pos _).le).trans ?_
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h3 (mul_nonneg hb (norm_nonneg v))]
  · change ‖level n * fderiv ℝ (b : E → ℝ) _ v‖ ≤ _
    rw [fderiv_of_notMem_tsupport ℝ hx,ContinuousLinearMap.zero_apply,mul_zero,norm_zero]
    positivity

end
end JabinWang.JFA
