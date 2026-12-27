import JabinWang.SobolevAverage
import JabinWang.DyadicGradient

/-!
# Local convolution bounds for Lemma 5

At a fixed starting radius the L^(d+1) cost is taken over one larger
ball. Every subsequent smoothing near its center uses this same cost.
The geometric choice of radii makes the loss from taking a local
average an integer power of two.
-/

namespace JabinWang.Morrey
open MeasureTheory Set Metric ContinuousLinearMap
open scoped Topology ContDiff

variable {d : ℕ} {f G : Cell d → ℝ} {M : ℝ} {x z : Cell d}

noncomputable def radius (d k : ℕ) : ℝ := 1 / 2 ^ ((d+1)*k)

noncomputable def regularize (f : Cell d → ℝ) (k : ℕ) :=
  smoothSeq volume f (dyadicScale d k)

noncomputable def localCost (G : Cell d → ℝ) (x : Cell d) (k : ℕ) :=
  ∫ y in closedBall x (4 * radius d k), |G y| ^ (d+1)

/-- A weak gradient with a common scalar majorant on the cover. -/
structure WeakField (f G : Cell d → ℝ) : Prop where
  integrable : LocallyIntegrable f volume
  power : LocallyIntegrable (fun x => |G x| ^ (d+1)) volume
  partials : ∀ j, ∃ g, WeakPartial volume f g (Pi.single j 1) ∧
    LocallyIntegrable g volume ∧ (∀ᵐ x ∂volume, |g x| ≤ |G x|)

theorem radius_pos (d k) : 0 < radius d k := by unfold radius; positivity

@[simp] theorem radius_zero (d) : radius d 0 = 1 := by simp [radius]

theorem radius_anti (d) : Antitone (radius d) := by
  intro k n h
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h))

theorem radius_add (d k n) : radius d (k+n) = radius d k * radius d n := by
  simp [radius, Nat.mul_add, pow_add]
  exact mul_comm _ _

theorem radius_scale (d k n) :
    (dyadicScale d (k+n) + 1 : ℝ) ^ d * radius d k ^ d =
      ((2 : ℝ) ^ (d*n)) ^ (d+1) := by
  have hm : 1 ≤ (2 : ℕ) ^ ((d+1)*(k+n)) := Nat.one_le_pow _ _ (by decide)
  rw [← mul_pow, dyadicScale, Nat.cast_sub hm, Nat.cast_one, sub_add_cancel, Nat.cast_pow,
    Nat.cast_ofNat, Nat.mul_add, pow_add, radius, mul_comm ((2:ℝ)^((d+1)*k)),
    mul_assoc, mul_one_div_cancel (by positivity : (2:ℝ)^((d+1)*k) ≠ 0), mul_one, ← pow_mul,
    ← pow_mul]
  congr 1
  ring

private theorem bump_bound (m : ℕ) (y : Cell d) :
    (smallBump (Cell d) m).normed volume y ≤ (m + 1 : ℝ) ^ d := by
  let φ := smallBump (Cell d) m
  refine (φ.normed_le_div_measure_closedBall_rIn volume y).trans_eq ?_
  rw [Measure.real, Real.volume_pi_closedBall _ φ.rIn_pos.le, Fintype.card_fin,
    ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two φ.rIn_pos.le) _)]
  change 1 / (2 * (1 / ((m : ℝ) + 1) / 2)) ^ d = _
  rw [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
  simp only [one_div, inv_pow, inv_inv]

theorem average_cost {k : ℕ} (hz : z ∈ closedBall x (2 * radius d k))
    (hG : LocallyIntegrable (fun y => |G y| ^ (d+1)) volume) (n : ℕ) :
    regularize (fun y => |G y| ^ (d+1)) (k+n) z ≤
      (dyadicScale d (k+n) + 1 : ℝ) ^ d * localCost G x k := by
  let m := dyadicScale d (k+n)
  let φ := smallBump (Cell d) m
  let a := fun y => |G y| ^ (d+1)
  let S := closedBall x (4 * radius d k)
  have hi : Integrable (S.indicator a) volume :=
    (hG.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  rw [regularize, smoothSeq, mollify, convolution_eq_swap, localCost,
    ← integral_indicator measurableSet_closedBall, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y =>
    mul_nonneg (φ.nonneg_normed _) (pow_nonneg (abs_nonneg _) _)) (hi.const_mul _) ?_
  filter_upwards with y
  change φ.normed volume (z-y) * a y ≤ (m+1 : ℝ)^d * S.indicator a y
  have hn (u) : 0 ≤ a u := pow_nonneg (abs_nonneg _) _
  by_cases hy : φ.normed volume (z-y) = 0
  · rw [hy, zero_mul]
    exact mul_nonneg (by positivity) (indicator_nonneg (fun u _ => hn u) _)
  have hy' : z-y ∈ ball 0 φ.rOut :=
    φ.support_normed_eq (μ := volume) ▸ (show z-y ∈ Function.support (φ.normed volume) from hy)
  have he : dist y z ≤ radius d k := by
    rw [dist_comm, dist_eq_norm]
    have hr : φ.rOut = radius d (k+n) := dyadicScale_radius d (k+n)
    exact (mem_ball_zero_iff.mp hy').le.trans
      (hr.le.trans (radius_anti d (Nat.le_add_right k n)))
  have hyS : y ∈ S := mem_closedBall.mpr ((dist_triangle y z x).trans
    (by linarith [mem_closedBall.mp hz, radius_pos d k]))
  rw [indicator_of_mem hyS]
  exact mul_le_mul_of_nonneg_right (bump_bound m _) (hn y)

theorem WeakField.power_bound (h : WeakField f G) (j : Fin d) (m : ℕ) (z : Cell d) :
    ‖fderiv ℝ (regularize f m) z (Pi.single j 1)‖ ^ (d+1) ≤
      regularize (fun y => |G y| ^ (d+1)) m z := by
  obtain ⟨g,hw,hg,hb⟩ := h.partials j
  let φ := smallBump (Cell d) (dyadicScale d m)
  have hi (a : Cell d → ℝ) (ha : LocallyIntegrable a volume) :
      Integrable (fun y => φ.normed volume y * a (z-y)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed ha z
  have hv : LocallyIntegrable (fun y => |g y| ^ (d+1)) volume := by
    refine h.power.mono ((hg.aestronglyMeasurable.aemeasurable.norm.pow_const _).aestronglyMeasurable)
      ?_
    filter_upwards [hb] with y hy
    simp only [Real.norm_eq_abs, abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  rw [regularize, hw.smoothSeq h.integrable, Real.norm_eq_abs]
  have hj := abs_integral_pow_le (f := fun y => g (z-y)) d φ.nonneg_normed φ.integrable_normed
    (φ.integral_normed (μ := volume)) (hi g hg) (hi _ hv)
  refine hj.trans (integral_mono_ae (hi _ hv) (hi _ h.power) ?_)
  filter_upwards [(Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hb]
    with y hy
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _) (φ.nonneg_normed _)

theorem WeakField.gradient_bound (h : WeakField f G) {k : ℕ} (hM : 0 ≤ M)
    (hc : localCost G x k ≤ M ^ (d+1) * radius d k ^ d)
    (n : ℕ) (j : Fin d) (hz : z ∈ closedBall x (2 * radius d k)) :
    ‖fderiv ℝ (regularize f (k+n)) z (Pi.single j 1)‖ ≤ M * 2^(d*n) := by
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (by positivity)
  refine (h.power_bound j _ z).trans ((average_cost hz h.power n).trans
    ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_))
  rw [mul_pow M, mul_left_comm, radius_scale]

end JabinWang.Morrey
