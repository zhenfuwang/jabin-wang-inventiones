import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiation of weighted averages over compact sets
-/

namespace JabinWang
namespace CompactAverage
open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : G → ℝ} {F : H × G → E}

def average (μ : Measure G) (k : G → ℝ) (F : H × G → E) (x : H) :=
  ∫ y, k y • F (x,y) ∂μ

def parameter (F : H × G → E) (z : H × G) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H G)

variable {μ : Measure G} {K : Set G}

omit [NormedSpace ℝ G] [NormedSpace ℝ H] in
theorem average_integrable (hK : IsCompact K) (hs : ∀ᵐ y ∂μ, y ∈ K)
    (hk : Integrable k μ) (hf : Continuous F)
    (x : H) : Integrable (fun y => k y • F (x,y)) μ := by
  have hc : Continuous (fun y => F (x,y)) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    hc.continuousOn
  refine (hk.norm.mul_const C).mono'
    (hk.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
  filter_upwards [hs] with y hy
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ hy) (norm_nonneg _)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem parameter_smooth (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (parameter F) :=
  (hf.fderiv_right (by simp)).clm_comp contDiff_const

variable [ProperSpace H]

theorem hasFDerivAt_average (hK : IsCompact K) (hs : ∀ᵐ y ∂μ, y ∈ K)
    (hk : Integrable k μ)
    (hf : ContDiff ℝ ∞ F) (x : H) :
    HasFDerivAt (average μ k F) (average μ k (parameter F) x) x := by
  have hd := (parameter_smooth hf).continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn hd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => k y • F (z,y)) (F' := fun z y => k y • parameter F (z,y))
    one_pos (Eventually.of_forall fun z => (average_integrable hK hs hk hf.continuous z).1)
    (average_integrable hK hs hk hf.continuous x)
    (average_integrable hK hs hk hd x).1 ?_ (hk.norm.mul_const C) ?_
  · filter_upwards [hs] with y hy
    intro z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (z,y) ⟨Metric.ball_subset_closedBall hz, hy⟩)
      (norm_nonneg _)
  · refine ae_of_all _ fun y z _ => ?_
    exact (((hf.differentiable (by simp) (z,y)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left z y)).const_smul (k y))

theorem average_direction (hK : IsCompact K) (hs : ∀ᵐ y ∂μ, y ∈ K)
    (hk : Integrable k μ)
    (hf : ContDiff ℝ ∞ F) (x v : H) :
    fderiv ℝ (average μ k F) x v =
      ∫ y, k y • fderiv ℝ F (x,y) (v,0) ∂μ := by
  rw [(hasFDerivAt_average hK hs hk hf x).fderiv, average,
    ContinuousLinearMap.integral_apply
      (average_integrable hK hs hk (parameter_smooth hf).continuous x)]
  rfl

/-- Smoothness may be iterated without differentiating the integrable weight. -/
theorem average_smooth (hK : IsCompact K) (hs : ∀ᵐ y ∂μ, y ∈ K)
    (hk : Integrable k μ) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (average μ k F) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_average hK hs hk hf x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_average hK hs hk hf x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (average μ k F) = average μ k (parameter F) from
      funext fun x => (hasFDerivAt_average hK hs hk hf x).fderiv]
    exact ih (parameter_smooth hf)

end

end CompactAverage

end JabinWang
