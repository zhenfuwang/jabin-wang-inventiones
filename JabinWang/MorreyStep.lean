import JabinWang.MorreyAverage

/-!
# Local increments at consecutive radii

Commuting two smoothings reduces each increment to two local
Lipschitz estimates. All evaluations stay within twice the initial
radius. The resulting geometric bound is summable.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric
open scoped ContDiff

variable {d k : ℕ} {f G : Cell d → ℝ} {M : ℝ} {x z w : Cell d}

theorem WeakField.lipschitz (h : WeakField f G) (hM : 0 ≤ M)
    (hc : localCost G x k ≤ M ^ (d+1) * radius d k ^ d)
    (n : ℕ) (hz : z ∈ closedBall x (2 * radius d k)) (hw : w ∈ closedBall x (2 * radius d k)) :
    dist (regularize f (k+n) z) (regularize f (k+n) w) ≤
      d * (M * 2^(d*n)) * dist z w := by
  have hs : ContDiff ℝ ∞ (regularize f (k+n)) := smoothSeq_smooth h.integrable _
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hs.differentiable (by simp) y) (fun y hy => ?_) hw hz
  let L := fderiv ℝ (regularize f (k+n)) y
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hlin : ContDiff ℝ ∞ L := L.contDiff
  have hb (j : Fin d) (u : Cell d) :
      ‖fderiv ℝ L u (Pi.single j 1)‖ ≤ M * 2^(d*n) := by
    rw [L.hasFDerivAt.fderiv]
    exact h.gradient_bound hM hc n j hy
  simpa only [map_zero, dist_zero_right] using
    lipschitz_of_partials (by positivity) hlin hb v 0

theorem inner_subset (hz : z ∈ closedBall x (radius d k)) :
    z ∈ closedBall x (2 * radius d k) :=
  closedBall_subset_closedBall (by linarith [radius_pos d k]) hz

theorem WeakField.error (h : WeakField f G) (hM : 0 ≤ M)
    (hc : localCost G x k ≤ M ^ (d+1) * radius d k ^ d)
    (hz : z ∈ closedBall x (radius d k)) (n m : ℕ) :
    dist (regularize (regularize f (k+n)) (k+m) z) (regularize f (k+n) z) ≤
      d * (M * 2^(d*n)) * radius d (k+m) := by
  have hs : Continuous (regularize f (k+n)) := (smoothSeq_smooth h.integrable _).continuous
  have hr : (smallBump (Cell d) (dyadicScale d (k+m))).rOut = radius d (k+m) :=
    dyadicScale_radius _ _
  refine (smallBump (Cell d) (dyadicScale d (k+m))).dist_normed_convolution_le
    hs.aestronglyMeasurable (fun y hy => ?_)
  have hyz : dist y z ≤ radius d (k+m) := (mem_ball.mp hy).le.trans_eq hr
  have hyx : y ∈ closedBall x (2 * radius d k) :=
    mem_closedBall.mpr ((dist_triangle y z x).trans (by
      linarith [mem_closedBall.mp hz, hyz.trans (radius_anti d (Nat.le_add_right k m))]))
  exact (h.lipschitz hM hc n hyx (inner_subset hz)).trans (mul_le_mul_of_nonneg_left hyz
    (by positivity))

noncomputable def increment (d : ℕ) (M : ℝ) (k : ℕ) :=
  d * M * (2^d + 1) * radius d k

theorem increment_nonneg (d : ℕ) (hM : 0 ≤ M) (k : ℕ) : 0 ≤ increment d M k :=
  mul_nonneg (by positivity) (radius_pos d k).le

theorem WeakField.step (h : WeakField f G) (hM : 0 ≤ M)
    (hc : localCost G x k ≤ M ^ (d+1) * radius d k ^ d)
    (hz : z ∈ closedBall x (radius d k)) (n : ℕ) :
    dist (regularize f (k+(n+1)) z) (regularize f (k+n) z) ≤
      increment d M k / 2^n := by
  have hn := h.error hM hc hz (n+1) n
  have ho := h.error hM hc hz n (n+1)
  have he : regularize (regularize f (k+n)) (k+(n+1)) z =
      regularize (regularize f (k+(n+1))) (k+n) z := smoothSeq_comm h.integrable _ _ _
  rw [he] at ho
  have hr := radius_anti d (Nat.add_le_add_left (Nat.le_succ n) k)
  refine (dist_triangle_left _ _ _).trans ((add_le_add hn
    (ho.trans (mul_le_mul_of_nonneg_left hr (by positivity)))).trans_eq ?_)
  rw [radius_add, increment]
  unfold radius
  rw [Nat.mul_succ, pow_add, Nat.add_mul d 1 n, one_mul, pow_add]
  field_simp

end JabinWang.Morrey
