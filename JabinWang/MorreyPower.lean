import JabinWang.MorreyAverage

/-!
# Higher powers on a ball with large average

The local oscillation estimate uses exponent d+1. Jensen's inequality
converts a large average at that exponent into a lower bound on any
positive integer multiple of it. The resulting estimate has exactly
one power of the ball volume.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric Set
open scoped ENNReal

private theorem power_cost {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {U : X → ℝ} {T : ℝ} {m : ℕ} (hm : 0 < m)
    (hv : 0 < μ.real univ) (hT : 0 ≤ T) (hn : ∀ x, 0 ≤ U x) (hi : Integrable U μ)
    (hj : Integrable (fun x => U x ^ m) μ) (ha : T * μ.real univ ≤ ∫ x, U x ∂μ) :
    T^m * μ.real univ ≤ ∫ x, U x ^ m ∂μ := by
  cases m with
  | zero => omega
  | succ m =>
    let V := μ.real univ
    have h1 : (∫ _ : X, V⁻¹ ∂μ) = 1 := by
      rw [integral_const, smul_eq_mul, mul_inv_cancel₀ hv.ne']
    have he : Integrable (fun x => |U x| ^ (m+1)) μ := by
      simpa only [abs_of_nonneg (hn _)] using hj
    have h := abs_integral_pow_le (μ := μ) (w := fun _ => V⁻¹) (f := U) m
      (fun _ => (inv_pos.mpr hv).le) (integrable_const _) h1 (hi.const_mul _) (he.const_mul _)
    simp only [abs_of_nonneg (hn _), integral_const_mul] at h
    have hle : T ≤ V⁻¹ * ∫ x, U x ∂μ :=
      (le_inv_mul_iff₀ hv).mpr ((mul_comm _ _).le.trans ha)
    rw [mul_comm, ← le_inv_mul_iff₀ hv]
    exact (pow_le_pow_left₀ hT (hle.trans (le_abs_self _)) (m+1)).trans h

variable {d k m : ℕ} {G : Cell d → ℝ} {x : Cell d} {T : ℝ}

theorem local_power (hm : 0 < m) (hT : 0 ≤ T)
    (hi : LocallyIntegrable (fun y => |G y| ^ (d+1)) volume)
    (hj : LocallyIntegrable (fun y => |G y| ^ ((d+1)*m)) volume)
    (hc : (8*T) ^ (d+1) * radius d k ^ d ≤ localCost G x k) :
    T ^ ((d+1)*m) * radius d k ^ d ≤
      ∫ y in closedBall x (4 * radius d k), |G y| ^ ((d+1)*m) := by
  let S := closedBall x (4 * radius d k)
  let μ := (volume : Measure (Cell d)).restrict S
  have hk := radius_pos d k
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall x (4 * radius d k)).measure_lt_top.ne
  have hv : μ.real univ = 8^d * radius d k ^ d := by
    unfold μ S
    rw [Measure.real, Measure.restrict_apply_univ,
      Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity), ← mul_pow]
    congr 1
    ring
  have hu : 0 < μ.real univ := by rw [hv]; positivity
  have hh : T^(d+1) * μ.real univ ≤ localCost G x k := by
    refine le_trans ?_ hc
    rw [hv, ← mul_assoc, mul_comm (T ^ (d+1)), mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ d)) (by positivity)) (by positivity)
  have he : Integrable (fun y => (|G y| ^ (d+1)) ^ m) μ := by
    simpa only [pow_mul] using
      (show Integrable (fun y => |G y| ^ ((d+1)*m)) μ from
        hj.integrableOn_isCompact (isCompact_closedBall _ _))
  have ha := power_cost hm hu (pow_nonneg hT (d+1)) (fun y => pow_nonneg (abs_nonneg (G y)) _)
    (hi.integrableOn_isCompact (isCompact_closedBall _ _)) he hh
  have hl : radius d k ^ d ≤ μ.real univ := by
    rw [hv]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  simp only [pow_mul]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans ha

end JabinWang.Morrey
