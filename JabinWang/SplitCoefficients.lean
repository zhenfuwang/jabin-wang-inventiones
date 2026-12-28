import JabinWang.SplitSlab
import JabinWang.SplitGronwall

/-!
# Intrinsic velocity and score bounds for equation (41)
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder
variable {R A G J K : ℝ}

theorem vectorSup_le (hm : GradientSize U B) : vectorSup U ≤ B := by
  have hx : ∀ᵐ x ∂torusVolume d, ‖vectorLength U x‖ ≤ B := by
    filter_upwards [hm.bound] with x h
    rw [Real.norm_eq_abs]
    exact le_of_sq_le_sq (by rw [sq_abs,vectorLength_sq]; exact h) hm.nonneg
  apply ENNReal.toReal_le_of_le_ofReal hm.nonneg
  simpa using eLpNorm_le_of_ae_bound (p := ∞) hx

theorem BoundedKernelDensity.exact_size (h : BoundedKernelDensity κ U B) :
    BoundedKernelDensity κ U (vectorSup U) := by
  have hm : Measurable (vectorLength U) := by
    unfold vectorLength
    exact (Finset.measurable_sum _ fun j _ => (h.density j).measurable.pow_const _).sqrt
  refine BoundedKernelDensity.of_mem h.density (memLp_top_of_bound hm.aestronglyMeasurable B ?_)
  filter_upwards [h.bound] with x hx
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq (by rw [sq_abs,vectorLength_sq]; exact hx) h.nonneg

theorem KernelSplit.velocity_size (h : KernelSplit κ W U K) (hk : 0 ≤ K) :
    BoundedKernelDensity (functionKernel U) U (vectorSup U) := by
  have hm := GradientSize.of_components hk (g := U) (fun j => ae_of_all _ (h.vector_bound j))
  exact (boundedKernelDensity_of_function hm.nonneg h.vector_meas h.vector_per hm.bound).exact_size

theorem Inviscid.W1Reference.euclidean_log_bound (h : W1Reference r T c B C) (hc : 0 < c) :
    LogScoreBound r T ((gradientMaximum r T).toReal / c) := by
  filter_upwards [h.gradientMaximum_bound,h.lower] with t ht hl
  filter_upwards [ht.bound,hl] with x hx hy
  simp only [div_pow,← Finset.sum_div]
  exact (div_le_div_of_nonneg_right hx (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hc.le hy 2))

/-- The separate norms in the coefficient of (41), including the
common measure of the divergence, at their actual values. -/
noncomputable def equation41Cost (κ : KernelDistribution d) (U : Fin d → Cell d → ℝ)
    (r : ℝ → Cell d → ℝ) (T β c : ℝ) : ℝ :=
  splitCost κ U β c (gradientMaximum r T).toReal (curvatureRate r T).toReal (vectorSup U)

theorem equation41Cost_nonneg (κ : KernelDistribution d) (U : Fin d → Cell d → ℝ)
    (r : ℝ → Cell d → ℝ) (T : ℝ) (hβ : 0 < β) (hc : 0 < c) :
    0 ≤ equation41Cost κ U r T β c :=
  splitCost_nonneg κ U hβ hc ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
end JabinWang
