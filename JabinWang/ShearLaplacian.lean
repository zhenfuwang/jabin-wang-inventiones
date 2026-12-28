import JabinWang.ShearCutoff

/-!
# Second derivatives of the shrinking periodic cutoffs
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

def lap (u : Cell m → ℝ) (y : Cell m) := ∑ j, cellPartial j (cellPartial j u) y

theorem lap_congr {y : Cell m} {u v : Cell m → ℝ} (h : u =ᶠ[𝓝 y] v) :
    lap u y = lap v y := by
  unfold lap
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh : cellPartial j u =ᶠ[𝓝 y] cellPartial j v :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ he => congrArg (· (Pi.single j 1)) he
  exact congrArg (fun D : Cell m →L[ℝ] ℝ => D (Pi.single j 1)) hh.fderiv_eq

theorem lap_continuous {u : Cell m → ℝ} (h : ContDiff ℝ ∞ u) : Continuous (lap u) := by
  have hd (j : Fin m) : ContDiff ℝ ∞ (cellPartial j u) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  exact continuous_finset_sum _ fun j _ =>
    ((hd j).continuous_fderiv (by simp)).clm_apply continuous_const

theorem lap_scaled (r : ℝ) (y : Cell m) :
    lap (scaled m r) y = r⁻¹ ^ 2 * lap (bump m) (r⁻¹ • y) := by
  rw [lap,lap,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let g := cellPartial j (bump m)
  have hd : ContDiff ℝ ∞ g :=
    ((show ContDiff ℝ ∞ (bump m) from (bump m).contDiff).fderiv_right
      (by simp)).clm_apply contDiff_const
  have he : cellPartial j (scaled m r) = fun z => r⁻¹ * g (r⁻¹ • z) :=
    funext (scaled_partial r j)
  have hg : HasFDerivAt (fun z => g (r⁻¹ • z))
      ((fderiv ℝ g (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (Cell m))) y :=
    ((hd.differentiable (by simp) _).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r⁻¹))
  rw [he,cellPartial,fderiv_const_mul hg.differentiableAt,hg.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,pow_two,mul_assoc]
  rfl

theorem lap_at (hr : 0 < r) (hr' : r ≤ 1) {y : Cell m} (hy : y ∈ testCell m) :
    lap (cutoff m r) y = r⁻¹ ^ 2 * lap (bump m) (r⁻¹ • (y + offset m)) := by
  rw [lap_congr (cutoff_local hr hr' hy),← lap_scaled]
  simp only [lap,cellPartial_shift]

theorem lap_away (hr : 0 < r) (hr' : r ≤ 1) {y : Cell m} (hy : y ∈ testCell m)
    (hz : r / 4 < radius y) : lap (cutoff m r) y = 0 := by
  rw [radius_eq hy] at hz
  have hc : Continuous (fun z : Cell m => ‖z + offset m‖) := by fun_prop
  have he : cutoff m r =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [cutoff_local hr hr' hy, hc.continuousAt.eventually (lt_mem_nhds hz)]
      with z he h using he.trans (scaled_zero hr (le_of_lt h))
  rw [lap_congr he]
  have hz' (j : Fin m) : cellPartial j (fun _ => 0) = (fun _ => 0) := by
    funext x
    simp [cellPartial]
  simp [lap,hz']

/-- The constant depends only on the fixed bump and the dimension. -/
theorem lap_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ y ∈ testCell m,
    ‖lap (cutoff m r) y‖ ≤ r⁻¹ ^ 2 * C := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Cell m) 1).exists_bound_of_continuousOn
    (lap_continuous (u := bump m) (bump m).contDiff).continuousOn
  refine ⟨max B 0,le_max_right _ _,fun r hr y hy => ?_⟩
  rcases lt_or_ge (r / 4) (radius y) with h | h
  · rw [lap_away hr.1 hr.2 hy h,norm_zero]
    exact mul_nonneg (sq_nonneg _) (le_max_right _ _)
  rw [lap_at hr.1 hr.2 hy,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((hB _ ?_).trans (le_max_left _ _)) (sq_nonneg _)
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le),
    inv_mul_le_iff₀ hr.1,← radius_eq hy]
  linarith [hr.1]

end

end Shear

end JabinWang
