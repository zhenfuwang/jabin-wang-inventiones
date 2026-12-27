import JabinWang.MorreyRealStep

/-!
# Two-point estimates from a one-sided local integral

Both approximation errors are controlled by balls centered at the
first point. The second point only has to lie in the starting ball.
Periodicity then permits taking the minimum distance on the torus.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric Real

variable {d k : ℕ} {q M : ℝ} {f G : Cell d → ℝ} {x z : Cell d}

noncomputable def localFactor (d : ℕ) (q : ℝ) :=
  2 * (d * (1 + growthBase d q)) / (1 - decay d q) + d

theorem localFactor_nonneg (hq : (d : ℝ) < q) : 0 ≤ localFactor d q := by
  have hb := growthBase_pos d q
  have hd := sub_pos.mpr (decay_lt_one hq)
  unfold localFactor
  positivity

theorem WeakFieldAt.oscillation (h : WeakFieldAt q f G) (hM : 0 ≤ M)
    (hc : costAt q G x k ≤ M ^ q * radius d k ^ d)
    (hz : z ∈ closedBall x (radius d k)) :
    |representative f x - representative f z| ≤ localFactor d q * M * radius d k := by
  have hx : x ∈ closedBall x (radius d k) := mem_closedBall_self (radius_pos _ _).le
  have ha (y) (hy : y ∈ closedBall x (radius d k)) :
      dist (regularize f k y) (representative f y) ≤ firstStep d q M k / (1 - decay d q) := by
    simpa only [Nat.add_zero, pow_zero, mul_one] using h.approximation hM hc hy 0
  have hl : dist (regularize f k x) (regularize f k z) ≤ d * M * radius d k := by
    have hh := (h.smooth hM hc 0).lipschitz (inner_subset hx) (inner_subset hz)
    rw [Nat.add_zero, pow_zero, mul_one, dist_comm x z] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (by positivity))
  rw [← Real.dist_eq]
  refine (dist_triangle4 _ (regularize f k x) (regularize f k z) _).trans
    ((add_le_add (add_le_add ((dist_comm _ _).le.trans (ha x hx)) hl) (ha z hz)).trans_eq ?_)
  unfold firstStep localFactor
  ring

theorem WeakFieldAt.distance (h : WeakFieldAt q f G)
    (hM : 0 ≤ M) (hc : ∀ k, costAt q G x k ≤ M ^ q * radius d k ^ d)
    {r : ℝ} (hr : dist x z ≤ r) (hu : r ≤ 1) :
    |representative f x - representative f z| ≤ localFactor d q * 2^(d+1) * M * r := by
  rcases (dist_nonneg.trans hr).eq_or_lt with he | he
  · have hx : x = z := dist_le_zero.mp (hr.trans_eq he.symm)
    rw [← he, mul_zero, hx, sub_self, abs_zero]
  obtain ⟨k,hk,hr'⟩ := radius_near d he hu
  have hz : z ∈ closedBall x (radius d k) := mem_closedBall.mpr
    ((dist_comm _ _).le.trans (hr.trans hk))
  exact (h.oscillation hM (hc k) hz).trans
    ((mul_le_mul_of_nonneg_left hr' (mul_nonneg (localFactor_nonneg h.dimension) hM)).trans_eq
      (by ring))

theorem WeakFieldAt.slope (h : WeakFieldAt q f G)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hM : 0 ≤ M) (hc : ∀ k, costAt q G x k ≤ M ^ q * radius d k ^ d) (y : Cell d) :
    |representative f x - representative f y| ≤
      localFactor d q * 2^(d+1) * M * ‖torusPoint (x-y)‖ := by
  obtain ⟨b,hb⟩ := torus_nearest x y
  have hh := h.distance hM hc hb (torus_radius _)
  rw [representative_periodic (hp b) y] at hh
  exact hh

end JabinWang.Morrey
