import JabinWang.InviscidRootMoment

/-!
# A uniform modulus of continuity for the roots

The dimension-dependent modulus follows from the local proof of
Lemma 5 applied to the unweighted (d+1)-th gradient moment. A common
modulus for all sufficiently high roots lets us propagate positivity.
-/

namespace JabinWang.Inviscid
open MeasureTheory Morrey Real FirstOrder Metric
open scoped ENNReal

variable {d n k : ℕ} {p : Cell d → ℝ} {c M : ℝ}

theorem CellLipschitz.periodic_size (h : CellLipschitz p) (b : Fin d → ℤ) :
    Function.Periodic (gradientSize p) (fun j => (b j : ℝ)) := by
  intro x
  simp only [gradientSize, fun j => cellPartial_periodic h.1 j b x]

theorem CellLipschitz.periodic_power (h : CellLipschitz p) (b : Fin d → ℤ) :
    Function.Periodic (fun x => |gradientSize p x| ^ (d+1)) (fun j => (b j : ℝ)) := by
  intro x
  simp only [h.periodic_size b x]

theorem CellLipschitz.power_integrable (h : CellLipschitz p) :
    Integrable (fun x => |gradientSize p x| ^ (d+1)) (torusVolume d) := by
  exact (h.size_mem _).integrable_norm_pow (Nat.succ_ne_zero d)

theorem CellLipschitz.field (h : CellLipschitz p) : WeakField p (gradientSize p) := by
  refine ⟨h.w11.locally_integrable, periodic_locallyIntegrable h.periodic_power h.power_integrable,
    fun j => ⟨_, h.w11.cover_partial j, h.w11.local_grad j, ae_of_all _ fun x => ?_⟩⟩
  rw [abs_of_nonneg (gradientSize_nonneg p x)]
  exact Finset.single_le_sum (f := fun i => |cellPartial i p x|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

theorem CellLipschitz.representative_eq (h : CellLipschitz p) : representative p = p :=
  Measure.eq_of_ae_eq h.field.agree h.field.continuous (Classical.choose_spec h.2).continuous

theorem CellLipschitz.local_cost (h : CellLipschitz p) (k : ℕ) {x : Cell d} (hx : ‖x‖ ≤ 1) :
    localCost (gradientSize p) x k ≤
      11 ^ d * ∫ y, gradientSize p y ^ (d+1) ∂torusVolume d := by
  have hi := h.field.power.integrableOn_isCompact (isCompact_closedBall (0 : Cell d) 5)
  have he : closedBall x (4 * radius d k) ⊆ closedBall 0 5 := by
    intro y hy
    have hr := (radius_anti d (Nat.zero_le k)).trans_eq (radius_zero d)
    have ho : dist x 0 ≤ 1 := mem_closedBall_zero_iff.mpr hx
    exact mem_closedBall.mpr ((dist_triangle _ x _).trans
      ((add_le_add (mem_closedBall.mp hy) ho).trans (by linarith)))
  refine (setIntegral_mono_set hi (ae_of_all _ fun _ => by positivity)
    (ae_of_all _ fun _ hy => he hy)).trans ?_
  simpa only [fun y => abs_of_nonneg (gradientSize_nonneg p y)] using
    enlarged_cost h.periodic_power h.power_integrable (fun _ => by positivity)

private theorem cancel_scale (d k : ℕ) :
    ((2 : ℝ) ^ (d*k)) ^ (d+1) * radius d k ^ d = 1 := by
  rw [radius, one_div, inv_pow, ← pow_mul, ← pow_mul,
    show d*k*(d+1) = (d+1)*k*d by ring, mul_inv_cancel₀ (by positivity)]

theorem CellLipschitz.oscillation (h : CellLipschitz p) (hM : 0 ≤ M)
    (hm : (∫ y, gradientSize p y ^ (d+1) ∂torusVolume d) ≤ M ^ (d+1))
    {x y : Cell d} (hx : ‖x‖ ≤ 1) (hy : dist x y ≤ radius d k) :
    |p x - p y| ≤ oscillationFactor d * (11 ^ d * M) / 2 ^ k := by
  have hu : 1 ≤ (11 : ℝ)^d := one_le_pow₀ (by norm_num)
  have hb : localCost (gradientSize p) x k ≤
      (11 ^ d * M * 2 ^ (d*k)) ^ (d+1) * radius d k ^ d := by
    rw [mul_pow, mul_assoc, cancel_scale, mul_one, mul_pow]
    exact (h.local_cost k hx).trans (mul_le_mul (le_self_pow₀ hu (Nat.succ_ne_zero d))
      hm (integral_nonneg fun _ => pow_nonneg (gradientSize_nonneg _ _) _) (by positivity))
  have he := h.field.oscillation (by positivity) hb (mem_closedBall.mpr
    ((dist_comm _ _).le.trans hy))
  rw [h.representative_eq] at he
  refine he.trans_eq ?_
  rw [radius, Nat.add_mul, Nat.one_mul, pow_add]
  field_simp

theorem root_oscillation (h : CellLipschitz p) (hc : 0 < c) (hl : ∀ x, c ≤ p x)
    (hM : 0 ≤ M) (hs : ScoreGrowth (law p) (spatialScore p) M) (hn : d+1 ≤ n)
    {x y : Cell d} (hx : ‖x‖ ≤ 1) (hy : dist x y ≤ radius d k) :
    |orderRoot n (p x) - orderRoot n (p y)| ≤ oscillationFactor d * (11 ^ d * M) / 2 ^ k :=
  (h.root hc hl n).oscillation hM (root_size_bound h hc hl hM hs (Nat.succ_pos _) hn) hx hy

end JabinWang.Inviscid
