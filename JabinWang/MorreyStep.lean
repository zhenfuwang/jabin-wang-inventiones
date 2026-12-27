import JabinWang.MorreySmoothBounds

/-!
# Local increments at consecutive radii

Commuting two smoothings reduces each increment to two local
Lipschitz estimates. All evaluations stay within twice the initial
radius. The resulting geometric bound is summable.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric

variable {d k : ℕ} {f G : Cell d → ℝ} {M : ℝ} {x z w : Cell d}

theorem WeakField.smooth (h : WeakField f G) (hM : 0 ≤ M)
    (hc : localCost G x k ≤ M ^ (d+1) * radius d k ^ d) (n : ℕ) :
    SmoothBound f x k n (M * 2^(d*n)) :=
  ⟨h.integrable, by positivity, fun j _ => h.gradient_bound hM hc n j⟩

theorem WeakField.lipschitz (h : WeakField f G) (hM : 0 ≤ M)
    (hc : localCost G x k ≤ M ^ (d+1) * radius d k ^ d)
    (n : ℕ) (hz : z ∈ closedBall x (2 * radius d k)) (hw : w ∈ closedBall x (2 * radius d k)) :
    dist (regularize f (k+n) z) (regularize f (k+n) w) ≤
      d * (M * 2^(d*n)) * dist z w :=
  (h.smooth hM hc n).lipschitz hz hw

theorem inner_subset (hz : z ∈ closedBall x (radius d k)) :
    z ∈ closedBall x (2 * radius d k) :=
  closedBall_subset_closedBall (by linarith [radius_pos d k]) hz

theorem WeakField.error (h : WeakField f G) (hM : 0 ≤ M)
    (hc : localCost G x k ≤ M ^ (d+1) * radius d k ^ d)
    (hz : z ∈ closedBall x (radius d k)) (n m : ℕ) :
    dist (regularize (regularize f (k+n)) (k+m) z) (regularize f (k+n) z) ≤
      d * (M * 2^(d*n)) * radius d (k+m) :=
  (h.smooth hM hc n).error hz m

noncomputable def increment (d : ℕ) (M : ℝ) (k : ℕ) :=
  d * M * (2^d + 1) * radius d k

theorem increment_nonneg (d : ℕ) (hM : 0 ≤ M) (k : ℕ) : 0 ≤ increment d M k :=
  mul_nonneg (by positivity) (radius_pos d k).le

theorem WeakField.step (h : WeakField f G) (hM : 0 ≤ M)
    (hc : localCost G x k ≤ M ^ (d+1) * radius d k ^ d)
    (hz : z ∈ closedBall x (radius d k)) (n : ℕ) :
    dist (regularize f (k+(n+1)) z) (regularize f (k+n) z) ≤
      increment d M k / 2^n := by
  rw [dist_comm]
  refine ((h.smooth hM hc n).step (h.smooth hM hc (n+1)) hz).trans_eq ?_
  rw [radius_add, increment]
  unfold radius
  rw [Nat.mul_succ, pow_add, Nat.add_mul d 1 n, one_mul, pow_add]
  field_simp
  rw [add_comm (1 : ℝ)]

end JabinWang.Morrey
