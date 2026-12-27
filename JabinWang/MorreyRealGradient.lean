import JabinWang.MorreyReal

/-!
# Growth of smoothed gradients at real exponents

Each refinement reduces the radius by a factor of 2^(d+1). At the
same time the gradient bound grows by a factor of 2^((d+1)d/q).
Their quotient is strictly less than one when q > d.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric Real ContinuousLinearMap

variable {d k : ℕ} {q M : ℝ} {f G : Cell d → ℝ} {x z : Cell d}

noncomputable def growthBase (d : ℕ) (q : ℝ) := ((2 : ℝ) ^ (d+1)) ^ ((d : ℝ) / q)
noncomputable def decay (d : ℕ) (q : ℝ) := growthBase d q / 2^(d+1)

theorem growthBase_pos (d : ℕ) (q : ℝ) : 0 < growthBase d q := by
  unfold growthBase
  positivity

theorem decay_pos (d : ℕ) (q : ℝ) : 0 < decay d q :=
  div_pos (growthBase_pos _ _) (by positivity)

theorem decay_lt_one (hq : (d : ℝ) < q) : decay d q < 1 := by
  have h : 1 < (2 : ℝ)^(d+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero d)
  have hp := (Nat.cast_nonneg d).trans_lt hq
  exact (div_lt_one (zero_lt_one.trans h)).mpr
    ((Real.rpow_lt_rpow_of_exponent_lt h ((div_lt_one hp).mpr hq)).trans_eq (Real.rpow_one _))

theorem growthBase_power (hq : 0 < q) (d n : ℕ) :
    (growthBase d q ^ n) ^ q = ((2 : ℝ) ^ (d*n)) ^ (d+1) := by
  rw [← Real.rpow_pow_comm (growthBase_pos d q).le, growthBase, ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ hq.ne', Real.rpow_natCast, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1
  ring

theorem WeakFieldAt.pos (h : WeakFieldAt q f G) : 0 < q := zero_lt_one.trans_le h.one

theorem WeakFieldAt.power_bound (h : WeakFieldAt q f G) (j : Fin d) (m : ℕ) (z : Cell d) :
    ‖fderiv ℝ (regularize f m) z (Pi.single j 1)‖ ^ q ≤
      regularize (fun y => |G y| ^ q) m z := by
  obtain ⟨g,hw,hg,hb⟩ := h.partials j
  let φ := smallBump (Cell d) (dyadicScale d m)
  have hi (a : Cell d → ℝ) (ha : LocallyIntegrable a volume) :
      Integrable (fun y => φ.normed volume y * a (z-y)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed ha z
  have hv : LocallyIntegrable (fun y => |g y| ^ q) volume := by
    refine h.power.mono ((hg.aestronglyMeasurable.aemeasurable.norm.pow_const q).aestronglyMeasurable)
      ?_
    filter_upwards [hb] with y hy
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _) hy h.pos.le
  rw [regularize, hw.smoothSeq h.integrable, Real.norm_eq_abs]
  have hj := weighted_rpow (u := fun y => g (z-y)) h.one φ.nonneg_normed
    φ.continuous_normed.measurable (φ.integral_normed (μ := volume)) (hi g hg) (hi _ hv)
  refine hj.trans (integral_mono_ae (hi _ hv) (hi _ h.power) ?_)
  filter_upwards [(Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hb]
    with y hy
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hy h.pos.le) (φ.nonneg_normed _)

theorem WeakFieldAt.gradient_bound (h : WeakFieldAt q f G) (hM : 0 ≤ M)
    (hc : costAt q G x k ≤ M ^ q * radius d k ^ d)
    (n : ℕ) (j : Fin d) (hz : z ∈ closedBall x (2 * radius d k)) :
    ‖fderiv ℝ (regularize f (k+n)) z (Pi.single j 1)‖ ≤ M * growthBase d q ^ n := by
  have hb := growthBase_pos d q
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) h.pos).mp
  refine (h.power_bound j _ z).trans ((average_cost_at hz h.power n).trans
    ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_))
  rw [Real.mul_rpow hM (by positivity), mul_left_comm, radius_scale, growthBase_power h.pos]

end JabinWang.Morrey
