import JabinWang.MorreyAverage

/-!
# Local increments from bounds on the smoothed partial derivatives

These estimates are independent of the Sobolev exponent. Commuting
two smoothing operators reduces the change of scale to estimates on
a pair of smooth functions over the same ball.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric
open scoped ContDiff

variable {d k n : ℕ} {f : Cell d → ℝ} {M L : ℝ} {x z w : Cell d}

structure SmoothBound (f : Cell d → ℝ) (x : Cell d) (k n : ℕ) (M : ℝ) : Prop where
  integrable : LocallyIntegrable f volume
  nonneg : 0 ≤ M
  partials : ∀ j : Fin d, ∀ y ∈ closedBall x (2 * radius d k),
    ‖fderiv ℝ (regularize f (k+n)) y (Pi.single j 1)‖ ≤ M

theorem SmoothBound.lipschitz (h : SmoothBound f x k n M)
    (hz : z ∈ closedBall x (2 * radius d k)) (hw : w ∈ closedBall x (2 * radius d k)) :
    dist (regularize f (k+n) z) (regularize f (k+n) w) ≤ d * M * dist z w := by
  have hs : ContDiff ℝ ∞ (regularize f (k+n)) := smoothSeq_smooth h.integrable _
  have hm := h.nonneg
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hs.differentiable (by simp) y) (fun y hy => ?_) hw hz
  let T := fderiv ℝ (regularize f (k+n)) y
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hb (j : Fin d) (u : Cell d) : ‖fderiv ℝ T u (Pi.single j 1)‖ ≤ M := by
    rw [T.hasFDerivAt.fderiv]
    exact h.partials j y hy
  simpa only [map_zero, dist_zero_right] using
    lipschitz_of_partials hm (show ContDiff ℝ ∞ T from T.contDiff) hb v 0

theorem SmoothBound.error (h : SmoothBound f x k n M)
    (hz : z ∈ closedBall x (radius d k)) (m : ℕ) :
    dist (regularize (regularize f (k+n)) (k+m) z) (regularize f (k+n) z) ≤
      d * M * radius d (k+m) := by
  have hs : Continuous (regularize f (k+n)) := (smoothSeq_smooth h.integrable _).continuous
  have hr : (smallBump (Cell d) (dyadicScale d (k+m))).rOut = radius d (k+m) :=
    dyadicScale_radius _ _
  refine (smallBump (Cell d) (dyadicScale d (k+m))).dist_normed_convolution_le
    hs.aestronglyMeasurable (fun y hy => ?_)
  have hyz : dist y z ≤ radius d (k+m) := (mem_ball.mp hy).le.trans_eq hr
  have hyx : y ∈ closedBall x (2 * radius d k) :=
    mem_closedBall.mpr ((dist_triangle y z x).trans (by
      linarith [mem_closedBall.mp hz, hyz.trans (radius_anti d (Nat.le_add_right k m))]))
  have hzx : z ∈ closedBall x (2 * radius d k) :=
    closedBall_subset_closedBall (by linarith [radius_pos d k]) hz
  exact (h.lipschitz hyx hzx).trans (mul_le_mul_of_nonneg_left hyz
    (mul_nonneg (Nat.cast_nonneg _) h.nonneg))

theorem SmoothBound.step (h : SmoothBound f x k n M) (h' : SmoothBound f x k (n+1) L)
    (hz : z ∈ closedBall x (radius d k)) :
    dist (regularize f (k+n) z) (regularize f (k+(n+1)) z) ≤
      d * (M + L) * radius d (k+n) := by
  have ha := h.error hz (n+1)
  have hb := h'.error hz n
  have he : regularize (regularize f (k+n)) (k+(n+1)) z =
      regularize (regularize f (k+(n+1))) (k+n) z := smoothSeq_comm h.integrable _ _ _
  rw [he] at ha
  have hr := radius_anti d (Nat.add_le_add_left (Nat.le_succ n) k)
  refine (dist_triangle_left _ _ _).trans ((add_le_add
    (ha.trans (mul_le_mul_of_nonneg_left hr (mul_nonneg (Nat.cast_nonneg _) h.nonneg)))
    hb).trans_eq ?_)
  ring

end JabinWang.Morrey
