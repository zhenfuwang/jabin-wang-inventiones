import JabinWang.VortexRadial
import JabinWang.BiotSavart

/-!
# A localized vortex with a smooth correction

The velocity agrees with the inverse-radius kernel on the disk of
radius one quarter. It vanishes on a collar of the boundary of the
centered square. The correction is smooth even at the pole.
-/

namespace JabinWang.Vortex
open Set Filter
open scoped ContDiff Topology

noncomputable def cutoff : ContDiffBump (0 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

noncomputable def regularFactor (α : ℝ) (s : ℝ) := α * (cutoff s - 1) / s

theorem regularFactor_smooth (α : ℝ) : ContDiff ℝ ∞ (regularFactor α) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s = 0
  · subst s
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [cutoff.eventuallyEq_one] with t ht
    simp [regularFactor, ht]
  exact (contDiffAt_const.mul (cutoff.contDiffAt.sub contDiffAt_const)).div
    contDiffAt_id hs

noncomputable def cutoffCorrection (α : ℝ) := rotatedRadial (regularFactor α)

theorem cutoff_smooth (α : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (cutoffCorrection α i) := by
  have hb := regularFactor_smooth α
  unfold cutoffCorrection rotatedRadial squareRadius
  fun_prop

theorem cutoff_correction (α : ℝ) : Correction (cutoffCorrection α) :=
  radial_correction ((regularFactor_smooth α).of_le (by simp))

noncomputable def cutoffKernel (α : ℝ) := biotSavart α (cutoffCorrection α)

theorem cutoff_eq (α : ℝ) (i : Fin 2) (x : Cell 2) :
    cutoffKernel α i x = α * velocity i x * cutoff (squareRadius (displacement x)) := by
  unfold cutoffKernel biotSavart cutoffCorrection lift rotatedRadial regularFactor velocity radial
  ring

theorem cutoff_radial (α : ℝ) (i : Fin 2) :
    cutoffKernel α i = lift (rotatedRadial (fun s => α * cutoff s / s) i) := by
  funext x
  rw [cutoff_eq]
  unfold velocity radial lift rotatedRadial
  ring

theorem cutoff_near (α : ℝ) (i : Fin 2) {x : Cell 2}
    (hx : squareRadius (displacement x) ≤ 1 / 16) :
    cutoffKernel α i x = α * velocity i x := by
  rw [cutoff_eq, cutoff.one_of_mem_closedBall, mul_one]
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (radius_nonneg _)]
  exact hx

theorem cutoff_far (α : ℝ) (i : Fin 2) {x : Cell 2}
    (hx : 1 / 8 ≤ squareRadius (displacement x)) :
    cutoffKernel α i x = 0 := by
  rw [cutoff_eq, cutoff.zero_of_le_dist, mul_zero]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (radius_nonneg _)]
  exact hx

end JabinWang.Vortex
