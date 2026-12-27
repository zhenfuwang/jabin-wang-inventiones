import JabinWang.TorusMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smooth parameter dependence of cell integrals with a fixed L¹ weight
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Cell d → ℝ} {F : H × Cell d → E}

def cellAverage (k : Cell d → ℝ) (F : H × Cell d → E) (x : H) :=
  ∫ y, k y • F (x,y) ∂torusVolume d

def parameterDerivative (F : H × Cell d → E) (z : H × Cell d) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H (Cell d))

private theorem in_closed_cell (d : ℕ) : ∀ᵐ y ∂torusVolume d, y ∈ Icc 0 1 := by
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
    with x hx
  exact ⟨fun j => (hx j (mem_univ j)).1, fun j => (hx j (mem_univ j)).2.le⟩

omit [NormedSpace ℝ H] in
theorem cellAverage_integrable (hk : Integrable k (torusVolume d)) (hf : Continuous F)
    (x : H) : Integrable (fun y => k y • F (x,y)) (torusVolume d) := by
  have hc : Continuous (fun y => F (x,y)) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : Cell d)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine (hk.norm.mul_const C).mono'
    (hk.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
  filter_upwards [in_closed_cell d] with y hy
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ hy) (norm_nonneg _)

theorem parameterDerivative_smooth (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (parameterDerivative F) :=
  (hf.fderiv_right (by simp)).clm_comp contDiff_const

variable [ProperSpace H]

theorem hasFDerivAt_cellAverage (hk : Integrable k (torusVolume d))
    (hf : ContDiff ℝ ∞ F) (x : H) :
    HasFDerivAt (cellAverage k F) (cellAverage k (parameterDerivative F) x) x := by
  have hd := (parameterDerivative_smooth hf).continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0 : Cell d))
    (b := 1))).exists_bound_of_continuousOn hd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => k y • F (z,y)) (F' := fun z y => k y • parameterDerivative F (z,y))
    one_pos (Eventually.of_forall fun z => (cellAverage_integrable hk hf.continuous z).1)
    (cellAverage_integrable hk hf.continuous x)
    (cellAverage_integrable hk hd x).1 ?_ (hk.norm.mul_const C) ?_
  · filter_upwards [in_closed_cell d] with y hy
    intro z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (z,y) ⟨Metric.ball_subset_closedBall hz, hy⟩)
      (norm_nonneg _)
  · refine ae_of_all _ fun y z _ => ?_
    exact (((hf.differentiable (by simp) (z,y)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left z y)).const_smul (k y))

theorem cellAverage_direction (hk : Integrable k (torusVolume d))
    (hf : ContDiff ℝ ∞ F) (x v : H) :
    fderiv ℝ (cellAverage k F) x v =
      ∫ y, k y • fderiv ℝ F (x,y) (v,0) ∂torusVolume d := by
  rw [(hasFDerivAt_cellAverage hk hf x).fderiv, cellAverage,
    ContinuousLinearMap.integral_apply
      (cellAverage_integrable hk (parameterDerivative_smooth hf).continuous x)]
  rfl

/-- Smoothness may be iterated without differentiating the integrable weight. -/
theorem cellAverage_smooth (hk : Integrable k (torusVolume d)) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (cellAverage k F) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_cellAverage hk hf x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_cellAverage hk hf x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (cellAverage k F) = cellAverage k (parameterDerivative F) from
      funext fun x => (hasFDerivAt_cellAverage hk hf x).fderiv]
    exact ih (parameterDerivative_smooth hf)

end

end JabinWang
