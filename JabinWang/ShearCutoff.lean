import JabinWang.ShearPower
import JabinWang.PeriodicCalculus

/-!
# Cutoffs at the pole of the shear and their exact masses
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

def cutoff (m : ℕ) (r : ℝ) (y : Cell m) := test m r (y + offset m)

def weight (m : ℕ) := ∫ y, bump m y

theorem weight_pos (m : ℕ) : 0 < weight m := by
  have hc := (bump m).continuous
  exact integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (bump m).hasCompactSupport)
    (fun _ => (bump m).nonneg) (x := 0)
    (by rw [(bump m).one_of_mem_closedBall (Metric.mem_closedBall_self (bump m).rIn_pos.le)]
        exact one_ne_zero)

theorem cutoff_periodic (m : ℕ) (hr : 0 < r) : PeriodicTest (cutoff m r) :=
  (periodic m hr).shift _

theorem cutoff_nonneg (hr : 0 < r) (hr' : r ≤ 1) (y : Cell m) : 0 ≤ cutoff m r y := by
  rw [cutoff,test_apply hr hr']
  exact (bump m).nonneg

theorem cutoff_bound (hr : 0 < r) (hr' : r ≤ 1) (y : Cell m) : ‖cutoff m r y‖ ≤ 1 :=
  test_bound hr hr' _

theorem cutoff_zero (hr : 0 < r) (hr' : r ≤ 1) {y : Cell m} (hy : r / 4 ≤ radius y) :
    cutoff m r y = 0 := by
  rw [cutoff,test_apply hr hr']
  exact scaled_zero hr hy

theorem cutoff_integral (m : ℕ) (hr : 0 < r) :
    (∫ y, cutoff m r y ∂torusVolume m) = r ^ m * weight m := by
  have he := periodized_pairing (smooth m r) (compact m hr) (fun _ => 1)
    (fun _ _ => rfl) (integrable_const _)
  simp only [one_mul] at he
  rw [show cutoff m r = (fun y => test m r (y + offset m)) from rfl,
    integral_cell_shift (periodic m hr).2, test, ← he]
  unfold scaled
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (bump m) hr.le]
  simp [weight,Cell]

/-- In a neighborhood of the closed fundamental cell only the central
translate can contribute. The local identity will also identify both
derivatives of the cutoff, including at the faces. -/
theorem cutoff_local (hr : 0 < r) (hr' : r ≤ 1) {y : Cell m} (hy : y ∈ testCell m) :
    cutoff m r =ᶠ[𝓝 y] fun z => scaled m r (z + offset m) := by
  have hc : ‖y + offset m‖ < 3 / 4 := by
    rw [← radius_eq hy]
    exact (radius_le y).trans_lt (by norm_num)
  have h : Continuous (fun z : Cell m => ‖z + offset m‖) := by fun_prop
  filter_upwards [(h.continuousAt (x := y)).eventually (gt_mem_nhds hc)] with z hz
  change ‖z + offset m‖ < 3 / 4 at hz
  change (∑' b : Fin m → ℤ, scaled m r (z + offset m + fun j => (b j : ℝ))) = _
  rw [tsum_eq_single 0]
  · simp only [Pi.zero_apply,Int.cast_zero]
    exact congrArg _ (add_zero _)
  intro b hb
  apply scaled_zero hr
  by_contra! hx
  apply hb
  ext j
  have ha := (norm_le_pi_norm _ j).trans_lt hx
  have hd := (norm_le_pi_norm _ j).trans_lt hz
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_lt] at ha hd
  have h₁ : (-1 : ℝ) < b j := by linarith [ha.1,hd.2]
  have h₂ : (b j : ℝ) < 1 := by linarith [ha.2,hd.1]
  have h₃ : -1 < b j := by exact_mod_cast h₁
  have h₄ : b j < 1 := by exact_mod_cast h₂
  change b j = 0
  omega

end

end Shear

end JabinWang
