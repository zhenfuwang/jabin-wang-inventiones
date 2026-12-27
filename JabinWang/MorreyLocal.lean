import JabinWang.MorreyContinuous
import JabinWang.TorusSlope

/-!
# The pointwise estimate of Lemma 5 on the flat torus

A dyadic family of balls suffices. The cost is normalized by the
d-th power of the starting radius. Their actual radius is four
times as large. This changes only the dimensional constant.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric

variable {d k : ℕ} {f G : Cell d → ℝ} {M : ℝ} {x z : Cell d}

noncomputable def oscillationFactor (d : ℕ) : ℝ := 4 * d * (2^d + 1) + d
noncomputable def slopeFactor (d : ℕ) : ℝ := oscillationFactor d * 2^(d+1)

theorem oscillationFactor_nonneg (d : ℕ) : 0 ≤ oscillationFactor d := by
  unfold oscillationFactor
  positivity

theorem slopeFactor_nonneg (d : ℕ) : 0 ≤ slopeFactor d :=
  mul_nonneg (oscillationFactor_nonneg _) (by positivity)

theorem WeakField.oscillation (h : WeakField f G) (hM : 0 ≤ M)
    (hc : localCost G x k ≤ M ^ (d+1) * radius d k ^ d)
    (hz : z ∈ closedBall x (radius d k)) :
    |representative f x - representative f z| ≤ oscillationFactor d * M * radius d k := by
  have hx : x ∈ closedBall x (radius d k) := mem_closedBall_self (radius_pos _ _).le
  have ha (y) (hy : y ∈ closedBall x (radius d k)) :
      dist (representative f y) (regularize f k y) ≤ 2 * increment d M k := by
    simpa only [Nat.add_zero, pow_zero, div_one] using h.approximation hM hc hy 0
  have hl : dist (regularize f k x) (regularize f k z) ≤ d * M * radius d k := by
    have hh := h.lipschitz hM hc 0 (inner_subset hx) (inner_subset hz)
    rw [Nat.add_zero, Nat.mul_zero, pow_zero, mul_one, dist_comm x z] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (by positivity))
  rw [← Real.dist_eq]
  refine (dist_triangle4 _ (regularize f k x) (regularize f k z) _).trans
    ((add_le_add (add_le_add (ha x hx) hl) ((dist_comm _ _).le.trans (ha z hz))).trans_eq ?_)
  unfold increment oscillationFactor
  ring

theorem radius_near (d : ℕ) {r : ℝ} (hr : 0 < r) (hle : r ≤ 1) :
    ∃ k, r ≤ radius d k ∧ radius d k ≤ 2^(d+1) * r := by
  have hp : 1 < (2 : ℝ) ^ (d+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near_of_lt_one hr hle
    (inv_pos.mpr (zero_lt_one.trans hp)) (inv_lt_one_of_one_lt₀ hp)
  have he : radius d k = ((2 : ℝ) ^ (d+1))⁻¹ ^ k := by rw [radius, one_div, inv_pow, pow_mul]
  refine ⟨k,hk'.trans_eq he.symm, ?_⟩
  rw [pow_succ, mul_comm, inv_mul_lt_iff₀ (zero_lt_one.trans hp)] at hk
  exact he.le.trans hk.le

theorem torus_radius (x : Cell d) : ‖torusPoint x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  exact (AddCircle.norm_le_half_period 1 (x := torusPoint x j) one_ne_zero).trans (by norm_num)

theorem WeakField.slope (h : WeakField f G)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hM : 0 ≤ M) (hc : ∀ k, localCost G x k ≤ M ^ (d+1) * radius d k ^ d) (y : Cell d) :
    |representative f x - representative f y| ≤ slopeFactor d * M * ‖torusPoint (x-y)‖ := by
  obtain ⟨b,hb⟩ := torus_nearest x y
  let z := y + fun j => (b j : ℝ)
  have he : representative f z = representative f y := representative_periodic (hp b) y
  rw [← he]
  rcases (norm_nonneg (torusPoint (x-y))).eq_or_lt with hu|hu
  · have hx : x = z := dist_le_zero.mp (hb.trans_eq hu.symm)
    rw [← hu, mul_zero, hx, sub_self, abs_zero]
  obtain ⟨k,hk,hr⟩ := radius_near d hu (torus_radius _)
  have hz : z ∈ closedBall x (radius d k) := mem_closedBall.mpr
    ((dist_comm _ _).le.trans (hb.trans hk))
  exact (h.oscillation hM (hc k) hz).trans
    ((mul_le_mul_of_nonneg_left hr (mul_nonneg (oscillationFactor_nonneg _) hM)).trans_eq
      (by unfold slopeFactor; ring))

end JabinWang.Morrey
