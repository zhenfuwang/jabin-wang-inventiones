import Checks.DetailedBalance
import JabinWang.SmoothConvolution
import JabinWang.BoundedKernel

/-!
# Smooth even interaction potentials

The Gibbs exponent sums W over ordered pairs. Both orders contribute
the same force, so its kernel is twice the gradient of W. Oddness
makes the self-interaction vanish.
-/

namespace JabinWang.Checks
open MeasureTheory Finset

variable {d : ℕ} {W : Cell d → ℝ}

structure PairPotential (W : Cell d → ℝ) : Prop where
  test : PeriodicTest W
  even : ∀ x, W (-x) = W x

noncomputable def gibbsKernel (W : Cell d → ℝ) (j : Fin d) (x : Cell d) : ℝ :=
  2 * cellPartial j W x

namespace PairPotential

theorem odd (h : PairPotential W) (j : Fin d) (x : Cell d) :
    cellPartial j W (-x) = -cellPartial j W x := by
  have he : (fun y => W (0 - y)) = W := funext fun y => by rw [zero_sub, h.even]
  have ha := cellPartial_reflect h.test 0 j
  rw [he] at ha
  simpa only [zero_sub] using congrFun ha (-x) |>.trans (by simp)

theorem kernel_test (h : PairPotential W) (j : Fin d) : PeriodicTest (gibbsKernel W j) :=
  ⟨contDiff_const.mul (h.test.partial j).1,
    fun a x => congrArg (fun r => 2 * r) ((h.test.partial j).2 a x)⟩

theorem kernel_zero (h : PairPotential W) (j : Fin d) : gibbsKernel W j 0 = 0 := by
  have hz := h.odd j 0
  rw [neg_zero] at hz
  unfold gibbsKernel
  linarith

theorem kernel_mean (h : PairPotential W) (j : Fin d) :
    (∫ x, gibbsKernel W j x ∂torusVolume d) = 0 := by
  simp only [gibbsKernel, integral_const_mul, h.test.integral_partial, mul_zero]

theorem split (h : PairPotential W) :
    ∃ B, 0 ≤ B ∧ KernelSplit (functionKernel (gibbsKernel W)) 0 (gibbsKernel W) B := by
  choose C hC using fun j => (h.kernel_test j).bounded
  have hp (j) (_ : j ∈ univ) : 0 ≤ C j := (norm_nonneg _).trans (hC j 0)
  have hb := sum_nonneg hp
  refine ⟨∑ j, C j, hb, fun _ _ => measurable_const, fun _ _ _ _ => rfl,
    fun _ _ _ => abs_zero.trans_le hb, fun _ _ => rfl,
    fun j => (h.kernel_test j).1.continuous.measurable, fun j => (h.kernel_test j).2,
    fun j x => (hC j x).trans (single_le_sum hp (mem_univ j)), h.kernel_zero, h.kernel_mean,
    fun j φ _ => ?_, fun _ _ => rfl⟩
  simp [functionKernel]

theorem membership (h : PairPotential W) :
    NegSobolev (functionKernel (gibbsKernel W)) ∧
      NegSobolev (kernelDiv (functionKernel (gibbsKernel W))) := by
  obtain ⟨_, hb, hs⟩ := h.split
  exact ⟨functionKernel_mem hs.vector_meas hs.vector_per hb hs.vector_bound hs.mean_zero,
    functionKernel_div_mem hs.vector_meas hs.vector_per hb hs.vector_bound⟩

end PairPotential
end JabinWang.Checks
