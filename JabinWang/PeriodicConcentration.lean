import JabinWang.PeriodizedTest
import JabinWang.NegativeSobolev
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Small tests with controlled variation on a flat torus
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ} {f : Cell d → ℝ} {r : ℝ}

/-- The integral of the absolute value can only decrease under
periodization. This uses a bounded periodic sign as the multiplier. -/
theorem periodized_norm_le (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ x, ‖periodized f x‖ ∂torusVolume d) ≤ ∫ x, ‖f x‖ := by
  let g (x : Cell d) := if 0 ≤ periodized f x then (1 : ℝ) else -1
  have ht := periodized_smooth hf hs
  have hp (a : Fin d → ℤ) : Function.Periodic g (fun j => (a j : ℝ)) := fun x => by
    simp only [g, ht.2 a x]
  have hm : Measurable g := Measurable.ite (measurableSet_le measurable_const
    ht.1.continuous.measurable) measurable_const measurable_const
  have hn (x : Cell d) : ‖g x‖ = 1 := by unfold g; split <;> simp
  have hi : Integrable g (torusVolume d) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => (hn x).le)
  have he (x : Cell d) : ‖periodized f x‖ = g x * periodized f x := by
    rw [Real.norm_eq_abs]
    unfold g
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_neg (not_le.mp h)]
  simp_rw [he]
  rw [← periodized_pairing hf hs g hp hi]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hf.continuous.integrable_of_hasCompactSupport hs).norm
  exact ae_of_all _ fun x => by simp only [norm_mul, hn, one_mul, le_refl]

namespace Concentration

def bump (d : ℕ) : ContDiffBump (0 : Cell d) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

def scaled (d : ℕ) (r : ℝ) (x : Cell d) := bump d (r⁻¹ • x)

def test (d : ℕ) (r : ℝ) := periodized (scaled d r)

theorem smooth (d : ℕ) (r : ℝ) : ContDiff ℝ ∞ (scaled d r) :=
  (bump d).contDiff.comp (contDiff_const.smul contDiff_id)

theorem compact (d : ℕ) (hr : 0 < r) : HasCompactSupport (scaled d r) :=
  (bump d).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero (α := Cell d) r⁻¹ (inv_ne_zero hr.ne'))

theorem periodic (d : ℕ) (hr : 0 < r) : PeriodicTest (test d r) :=
  periodized_smooth (smooth d r) (compact d hr)

theorem scaled_partial (r : ℝ) (j : Fin d) (x : Cell d) :
    cellPartial j (scaled d r) x = r⁻¹ * cellPartial j (bump d) (r⁻¹ • x) := by
  have hd : HasFDerivAt (scaled d r) ((fderiv ℝ (bump d) (r⁻¹ • x)).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ (Cell d))) x :=
    (((bump d).contDiff : ContDiff ℝ ∞ (bump d)).differentiable (by simp) _).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r⁻¹)
  simp [cellPartial, hd.fderiv]

theorem partial_bound (hr : 0 < r) (j : Fin d) :
    (∫ x, ‖cellPartial j (test d r) x‖ ∂torusVolume d) ≤
      r⁻¹ * (r ^ d * ∫ x, ‖cellPartial j (bump d) x‖) := by
  have hd : ContDiff ℝ ∞ (cellPartial j (scaled d r)) :=
    ((smooth d r).fderiv_right (by simp)).clm_apply contDiff_const
  rw [test, cellPartial_periodized (smooth d r) (compact d hr)]
  refine (periodized_norm_le hd ((compact d hr).fderiv_apply ℝ _)).trans_eq ?_
  simp only [scaled_partial, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ‖cellPartial j (bump d) x‖) hr.le]
  simp [Cell]

theorem scaled_zero (hr : 0 < r) {x : Cell d} (hx : r / 4 ≤ ‖x‖) :
    scaled d r x = 0 := by
  apply (bump d).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  change (1 : ℝ) / 4 ≤ r⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ hr]
  linarith

def center (x : Cell d) : Cell d := fun j => x j - round (x j)

theorem test_apply (hr : 0 < r) (hr' : r ≤ 1) (x : Cell d) :
    test d r x = scaled d r (center x) := by
  let a : Fin d → ℤ := fun j => -round (x j)
  have hz (b : Fin d → ℤ) (hb : b ≠ a) :
      scaled d r (x + (fun j => (b j : ℝ))) = 0 := by
    apply scaled_zero hr
    by_contra! h
    apply hb
    funext j
    have hv := (norm_le_pi_norm _ j).trans_lt h
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_lt] at hv
    have he : round (x j + (b j : ℝ)) = 0 :=
      round_eq_zero_iff.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [round_add_intCast] at he
    change b j = -round (x j)
    omega
  change (∑' b : Fin d → ℤ, scaled d r (x + fun j => (b j : ℝ))) = _
  rw [tsum_eq_single a hz]
  congr 1
  ext j
  simp [center, a, sub_eq_add_neg]

theorem test_at_zero (d : ℕ) (hr : 0 < r) (hr' : r ≤ 1) : test d r 0 = 1 := by
  have he : center (0 : Cell d) = 0 := by ext; simp [center]
  rw [test_apply hr hr', he, scaled, smul_zero]
  exact (bump d).one_of_mem_closedBall (Metric.mem_closedBall_self (bump d).rIn_pos.le)

theorem test_bound (hr : 0 < r) (hr' : r ≤ 1) (x : Cell d) : ‖test d r x‖ ≤ 1 := by
  rw [test_apply hr hr', scaled, Real.norm_of_nonneg (bump d).nonneg]
  exact (bump d).le_one

end Concentration

end

end JabinWang
