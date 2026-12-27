import JabinWang.VortexCutoff

/-!
# Smooth periodic extension away from the poles

The half-open representative of a circle coordinate jumps at the
seam. Near each such seam the localized velocity is identically zero.
Thus the only exceptions to global smoothness lie on the integer lattice.
-/

namespace JabinWang.Vortex
open Filter Set
open scoped ContDiff Topology

theorem centered_sub (x : ℝ) : centered x = x - ↑⌊x + 1 / 2⌋ := by
  unfold centered Int.fract
  ring

theorem centered_shift (x y : ℝ) : centered (y - x + centered x) = centered y := by
  rw [centered_sub x, show y - x + (x - ↑⌊x + 1 / 2⌋) = y - ↑⌊x + 1 / 2⌋ by ring,
    sub_eq_add_neg, ← Int.cast_neg, centered_periodic]

theorem centered_smooth {x : ℝ} (hx : centered x ≠ -(1 / 2)) :
    ContDiffAt ℝ ∞ centered x := by
  have h : centered x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    ⟨lt_of_le_of_ne (centered_mem x).1 (Ne.symm hx), (centered_mem x).2⟩
  let g := fun y : ℝ => y - x + centered x
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  apply (hg.contDiffAt (x := x)).congr_of_eventuallyEq
  have hev : ∀ᶠ y in 𝓝 x, g y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    hg.continuous.continuousAt (isOpen_Ioo.mem_nhds (by simpa [g] using h))
  filter_upwards [hev] with y hy
  exact (centered_shift x y).symm.trans (centered_eq ⟨hy.1.le, hy.2⟩)

theorem centered_at_seam {x y : ℝ} (hx : centered x = -(1 / 2))
    (hy : dist y x < 1 / 8) : 1 / 8 ≤ centered y ^ 2 := by
  rw [Real.dist_eq, abs_lt] at hy
  rw [← centered_shift x y, hx]
  by_cases h : x ≤ y
  · rw [centered_eq ⟨by linarith, by linarith⟩]
    nlinarith [hy.2]
  rw [← centered_one (y - x + -(1 / 2)), centered_eq ⟨by linarith, by linarith⟩]
  nlinarith [hy.1]

theorem radius_zero_iff (x : Cell 2) :
    squareRadius (displacement x) = 0 ↔ ∀ i, ∃ n : ℤ, x i = (n : ℝ) := by
  constructor
  · intro h i
    rw [radius_split i] at h
    have hz : centered (x i) = 0 := by
      change displacement x i = 0
      nlinarith [sq_nonneg (displacement x (other i))]
    exact ⟨⌊x i + 1 / 2⌋, sub_eq_zero.mp ((centered_sub _).symm.trans hz)⟩
  · intro h
    have hz (i : Fin 2) : displacement x i = 0 := by
      obtain ⟨n, hn⟩ := h i
      rw [displacement, hn, ← zero_add (n : ℝ), centered_periodic, centered_eq (by norm_num)]
    simp [squareRadius, hz]

theorem cutoff_periodic_smooth (α : ℝ) (i : Fin 2) {x : Cell 2}
    (hx : ¬ ∀ j, ∃ n : ℤ, x j = (n : ℝ)) : ContDiffAt ℝ ∞ (cutoffKernel α i) x := by
  by_cases hs : ∀ j, centered (x j) ≠ -(1 / 2)
  · have hd : ContDiffAt ℝ ∞ displacement x := by
      rw [contDiffAt_pi]
      exact fun j => (centered_smooth (hs j)).comp x (by fun_prop)
    have hr : ContDiffAt ℝ ∞ (fun y => squareRadius (displacement y)) x := by
      unfold squareRadius
      fun_prop
    have hne := mt (radius_zero_iff x).mp hx
    have hc : ContDiffAt ℝ ∞ (fun y => cutoff (squareRadius (displacement y))) x :=
      cutoff.contDiffAt.comp x hr
    rw [show cutoffKernel α i = fun y => α * velocity i y * cutoff (squareRadius (displacement y))
      from funext (cutoff_eq _ _)]
    unfold velocity radial
    fun_prop (disch := exact hne)
  push Not at hs
  obtain ⟨j, hj⟩ := hs
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  have he : ∀ᶠ y in 𝓝 x, y j ∈ Metric.ball (x j) (1 / 8) :=
    (continuous_apply j).continuousAt (Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [he] with y hy
  apply cutoff_far
  rw [radius_split j]
  exact (centered_at_seam hj hy).trans (le_add_of_nonneg_right (sq_nonneg _))

end JabinWang.Vortex
