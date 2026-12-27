import JabinWang.MorreyRealGradient
import JabinWang.MorreySmoothBounds

/-!
# Summable increments for q greater than the dimension

The common smoothing sequence converges locally uniformly to the
same representative for every admissible exponent. Both the gradient
growth and the shrinking radii enter the ratio of the geometric tail.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric Real Filter Topology

variable {d k : ℕ} {q M : ℝ} {f G : Cell d → ℝ} {x z : Cell d}

theorem WeakFieldAt.smooth (h : WeakFieldAt q f G) (hM : 0 ≤ M)
    (hc : costAt q G x k ≤ M ^ q * radius d k ^ d) (n : ℕ) :
    SmoothBound f x k n (M * growthBase d q ^ n) :=
  ⟨h.integrable, mul_nonneg hM (pow_nonneg (growthBase_pos d q).le _),
    fun j _ => h.gradient_bound hM hc n j⟩

noncomputable def firstStep (d : ℕ) (q M : ℝ) (k : ℕ) :=
  d * M * (1 + growthBase d q) * radius d k

theorem WeakFieldAt.step (h : WeakFieldAt q f G) (hM : 0 ≤ M)
    (hc : costAt q G x k ≤ M ^ q * radius d k ^ d)
    (hz : z ∈ closedBall x (radius d k)) (n : ℕ) :
    dist (regularize f (k+n) z) (regularize f (k+(n+1)) z) ≤
      firstStep d q M k * decay d q ^ n := by
  refine ((h.smooth hM hc n).step (h.smooth hM hc (n+1)) hz).trans_eq ?_
  rw [radius_add, firstStep, decay, div_pow, show radius d n = 1 / (2 : ℝ)^((d+1)*n) from rfl,
    pow_mul, pow_succ (growthBase d q) n]
  ring

theorem cost_at_unit (d : ℕ) (G : Cell d → ℝ) (x : Cell d) {q : ℝ} (hq : 0 < q) :
    ∃ M, 0 ≤ M ∧ costAt q G x 0 ≤ M ^ q * radius d 0 ^ d := by
  have he : 0 ≤ costAt q G x 0 := integral_nonneg fun _ => by positivity
  refine ⟨costAt q G x 0 ^ q⁻¹, Real.rpow_nonneg he _, ?_⟩
  rw [Real.rpow_inv_rpow he hq.ne', radius_zero, one_pow, mul_one]

theorem WeakFieldAt.tendsto (h : WeakFieldAt q f G) (x : Cell d) :
    Tendsto (fun n => regularize f n x) atTop (𝓝 (representative f x)) := by
  obtain ⟨M,hM,hc⟩ := cost_at_unit d G x h.pos
  have hs (n) : dist (regularize f n x) (regularize f (n+1) x) ≤
      firstStep d q M 0 * decay d q ^ n := by
    simpa only [zero_add] using h.step hM hc (mem_closedBall_self (radius_pos d _).le) n
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (decay_lt_one h.dimension) hs)
  rw [representative, ha.limUnder_eq]
  exact ha

theorem WeakFieldAt.approximation (h : WeakFieldAt q f G) (hM : 0 ≤ M)
    (hc : costAt q G x k ≤ M ^ q * radius d k ^ d)
    (hz : z ∈ closedBall x (radius d k)) (n : ℕ) :
    dist (regularize f (k+n) z) (representative f z) ≤
      firstStep d q M k * decay d q ^ n / (1 - decay d q) := by
  have ht : Tendsto (fun m => regularize f (k+m) z) atTop (𝓝 (representative f z)) :=
    (h.tendsto z).comp (tendsto_atTop_mono (fun m => Nat.le_add_left m k) tendsto_id)
  exact dist_le_of_le_geometric_of_tendsto _ _ (decay_lt_one h.dimension) (h.step hM hc hz) ht n

theorem WeakFieldAt.continuous (h : WeakFieldAt q f G) : Continuous (representative f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨M,hM,hc⟩ := cost_at_unit d G x h.pos
  have ht : Tendsto (fun n : ℕ => firstStep d q M 0 * decay d q ^ n / (1 - decay d q))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (decay_pos d q).le
      (decay_lt_one h.dimension)).const_mul (firstStep d q M 0)).div_const (1 - decay d q)
  have hu : TendstoUniformlyOn (regularize f) (representative f) atTop
      (closedBall x (radius d 0)) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro z hz
    rw [dist_comm]
    simpa only [zero_add] using (h.approximation hM hc hz n).trans_lt hn
  have he := hu.continuousOn (Eventually.of_forall fun n =>
    (smoothSeq_smooth h.integrable (dyadicScale d n)).continuous.continuousOn)
  exact he.continuousAt (closedBall_mem_nhds x (radius_pos _ _))

theorem WeakFieldAt.agree (h : WeakFieldAt q f G) : representative f =ᵐ[volume] f := by
  filter_upwards [smoothSeq_ae h.integrable] with y hy
  exact tendsto_nhds_unique (h.tendsto y) (hy.comp (dyadicScale_tendsto d))

end JabinWang.Morrey
