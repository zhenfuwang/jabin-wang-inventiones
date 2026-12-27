import JabinWang.MorreyStep

/-!
# A continuous representative for Lemma 5

The spatial averages converge uniformly on each unit ball. Their
limit is fixed by the original field and agrees with it almost
everywhere. The same telescoping bound at a smaller starting radius
gives the local oscillation estimate.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric Filter
open scoped Topology

variable {d k : ℕ} {f G : Cell d → ℝ} {M : ℝ} {x z : Cell d}

theorem geometric_tail {a : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ n, dist (a (n+1)) (a n) ≤ A / 2^n) {n m : ℕ} (hn : n ≤ m) :
    dist (a n) (a m) ≤ 2 * A / 2^n := by
  have hs : dist (a n) (a m) ≤ 2 * A / 2^n - 2 * A / 2^m := by
    induction m, hn using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      refine (dist_triangle _ (a m) _).trans ((add_le_add ih
        ((dist_comm _ _).le.trans (ha m))).trans_eq ?_)
      rw [pow_succ]
      ring
  exact hs.trans (sub_le_self _ (by positivity))

theorem geometric_zero (A : ℝ) : Tendsto (fun n : ℕ => 2 * A / 2^n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

noncomputable def representative (f : Cell d → ℝ) (x : Cell d) :=
  limUnder atTop (fun n => regularize f n x)

theorem unit_bound (G : Cell d → ℝ) (x : Cell d) :
    ∃ M : ℝ, 0 ≤ M ∧ localCost G x 0 ≤ M ^ (d+1) * radius d 0 ^ d := by
  let M := max 1 (localCost G x 0)
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨M, zero_le_one.trans hM, ?_⟩
  rw [radius_zero, one_pow, mul_one]
  exact (le_max_right _ _).trans (le_self_pow₀ hM (Nat.succ_ne_zero _))

theorem WeakField.tendsto (h : WeakField f G) (x : Cell d) :
    Tendsto (fun n => regularize f n x) atTop (𝓝 (representative f x)) := by
  obtain ⟨M,hM,hc⟩ := unit_bound G x
  have hs (n) : dist (regularize f (n+1) x) (regularize f n x) ≤ increment d M 0 / 2^n := by
    simpa only [zero_add] using h.step hM hc (mem_closedBall_self (radius_pos d _).le) n
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' (s := fun n => regularize f n x) _
      (fun _ _ hn => geometric_tail (a := fun m => regularize f m x) (increment_nonneg d hM 0)
        hs hn) (geometric_zero (increment d M 0)))
  rw [representative, ha.limUnder_eq]
  exact ha

theorem WeakField.approximation (h : WeakField f G) (hM : 0 ≤ M)
    (hc : localCost G x k ≤ M ^ (d+1) * radius d k ^ d)
    (hz : z ∈ closedBall x (radius d k)) (n : ℕ) :
    dist (representative f z) (regularize f (k+n) z) ≤ 2 * increment d M k / 2^n := by
  rw [dist_comm]
  have ht : Tendsto (fun m => regularize f (k+m) z) atTop (𝓝 (representative f z)) :=
    (h.tendsto z).comp (tendsto_atTop_mono (fun m => Nat.le_add_left m k) tendsto_id)
  refine le_of_tendsto (tendsto_const_nhds.dist ht) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact geometric_tail (a := fun l => regularize f (k+l) z) (increment_nonneg _ hM _)
    (h.step hM hc hz) hm

theorem WeakField.continuous (h : WeakField f G) : Continuous (representative f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨M,hM,hc⟩ := unit_bound G x
  have hu : TendstoUniformlyOn (regularize f) (representative f) atTop
      (closedBall x (radius d 0)) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [(geometric_zero (increment d M 0)).eventually (gt_mem_nhds hε)] with n hn
    intro z hz
    simpa only [zero_add] using (h.approximation hM hc hz n).trans_lt hn
  have he := hu.continuousOn (Eventually.of_forall fun n =>
    (smoothSeq_smooth h.integrable (dyadicScale d n)).continuous.continuousOn)
  exact he.continuousAt (closedBall_mem_nhds x (radius_pos _ _))

theorem WeakField.agree (h : WeakField f G) : representative f =ᵐ[volume] f := by
  filter_upwards [smoothSeq_ae h.integrable] with y hy
  exact tendsto_nhds_unique (h.tendsto y) (hy.comp (dyadicScale_tendsto d))

theorem representative_periodic {b : Cell d} (h : Function.Periodic f b) :
    Function.Periodic (representative f) b := by
  intro x
  simp only [representative, regularize, fun n => smoothSeq_periodic (μ := volume) h n x]

end JabinWang.Morrey
