import JabinWang.JFA.LogWeight

/-!
# Smooth weights for noncompact tests

Convolving at a fixed scale preserves a global Lipschitz bound. The
bounded error preserves integrability of the negative exponential.
-/

namespace JabinWang.JFA
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped Convolution ContDiff Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
  {m : Measure E} [m.IsAddHaarMeasure] {L β r : ℝ} {W : E → ℝ}

theorem smoothAt_lipschitz (hL : 0 ≤ L) (hW : ∀ x y, dist (W x) (W y) ≤ L * dist x y)
    (hr : 0 < r) (m : Measure E) [m.IsAddHaarMeasure] :
    LipschitzWith ⟨L,hL⟩ (smoothAt m hr W) := by
  have hc := (LipschitzWith.of_dist_le_mul (K := ⟨L,hL⟩) hW).continuous
  let φ := (bump E hr).normed m
  have hi (x : E) : Integrable (fun z => φ z * W (x-z)) m :=
    (bump E hr).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      (bump E hr).continuous_normed hc.locallyIntegrable x
  have hm : (∫ z, φ z ∂m) = 1 := (bump E hr).integral_normed
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  change |(∫ z, φ z * W (x-z) ∂m) - (∫ z, φ z * W (y-z) ∂m)| ≤ L * dist x y
  rw [← integral_sub (hi x) (hi y),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((integrable_of_integral_eq_one hm).mul_const (L * dist x y)) ?_).trans_eq ?_
  · refine ae_of_all _ fun z => ?_
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (show 0 ≤ φ z from (bump E hr).nonneg_normed _),
      ← dist_eq_norm_sub]
    exact mul_le_mul_of_nonneg_left ((hW _ _).trans_eq (by rw [dist_sub_right]))
      ((bump E hr).nonneg_normed _)
  · rw [integral_mul_const,hm,one_mul]

structure SmoothWeight (m : Measure E) (W : E → ℝ) (L β : ℝ) : Prop extends TailWeight m W β where
  smooth : ContDiff ℝ ∞ W
  constant : 0 ≤ L
  derivative : ∀ z v, ‖fderiv ℝ W z v‖ ≤ L * ‖v‖

theorem TailWeight.smooth (h : TailWeight m W β) (hL : 0 ≤ L)
    (hW : ∀ x y, dist (W x) (W y) ≤ L * dist x y) :
    ∃ β' U, SmoothWeight m U L β' ∧ ∀ x, dist (U x) (W x) ≤ 2 * L := by
  let U := smoothAt m (show (0:ℝ) < 1 from one_pos) W
  have hc := (LipschitzWith.of_dist_le_mul (K := ⟨L,hL⟩) hW).continuous
  have hd : ContDiff ℝ ∞ U := smoothAt_smooth _ hc.locallyIntegrable
  have he (x : E) : dist (U x) (W x) ≤ 2 * L := by
    refine smoothAt_distance _ _ (by positivity) hc.aestronglyMeasurable fun y hy => ?_
    exact (hW y x).trans ((mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hL).trans_eq (by ring))
  have hl : LipschitzWith ⟨L,hL⟩ U := smoothAt_lipschitz hL hW _ m
  have hn (x : E) : 0 ≤ U x := by
    unfold U
    rw [smoothAt_eq]
    exact integral_nonneg fun y => mul_nonneg ((bump E _).nonneg_normed _) (h.nonneg _)
  have hi : Integrable (fun x => Real.exp (-U x)) m := by
    refine (h.integrable.const_mul (Real.exp (2*L))).mono' hd.continuous.neg.rexp.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,Real.exp_le_exp]
    have ht := he x
    rw [Real.dist_eq] at ht
    linarith [(abs_le.mp ht).1]
  refine ⟨_,U,⟨⟨hd.continuous.measurable,hn,hi,le_rfl⟩,hd,hL,fun z v => ?_⟩,he⟩
  exact ((fderiv ℝ U z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg _))

theorem smooth_logWeight (m : Measure E) [m.IsAddHaarMeasure] (P : Measure E)
    [IsProbabilityMeasure P] :
    ∃ β W, SmoothWeight m W (decay E) β ∧
      ∀ x, dist (W x) (logWeight P (decay E) x) ≤ 2 * decay E := by
  obtain ⟨β,h⟩ := logWeight_tail m P
  exact h.smooth (decay_pos E).le (logWeight_bound P (decay_pos E).le)

end
end JabinWang.JFA
