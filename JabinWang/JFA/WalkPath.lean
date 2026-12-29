import JabinWang.JFA.GridTime
import JabinWang.JFA.Walk

/-!
# The discrete entropy inequality on every time prefix

At a time between two nodes the terminal density is the one after the
velocity step. This pays for the entire last step, and therefore also
for the fraction included in the time integral.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence

def amplitude (τ h : ℝ) := Real.sqrt (2 * τ * h)

theorem variance {τ h : ℝ} (hτ : 0 ≤ τ) (hh : 0 < h) : amplitude τ h ^ 2 / 2 = τ * h := by
  rw [amplitude,Real.sq_sqrt (by positivity)]
  ring

namespace Rule
variable {J Y : Type*} [MeasurableSpace Y] {m : Measure Y} {p : Y → ℝ}
    [Fintype J] [DecidableEq J] (R : Rule m J) (hp : Density m p) {h τ T t : ℝ}

def before (h : ℝ) := interpolate h (R.pre hp)
def after (h : ℝ) := interpolate h (R.post hp)
def currents (τ h : ℝ) (j : J) (w : ℝ × Y) :=
  R.flux hp (amplitude τ h) (cell h w.1) j w.2

def production (τ h : ℝ) :=
  cost (Function.uncurry (R.after hp h)) (R.currents hp τ h)

theorem before_path (h T : ℝ) : DensityPath m (R.before hp h) T :=
  path_interpolate h T (R.pre_density hp)

theorem after_path (h T : ℝ) : DensityPath m (R.after hp h) T :=
  path_interpolate h T (R.post_density hp)

theorem before_density (h t : ℝ) : Density m (R.before hp h t) :=
  R.pre_density hp (cell h t)

theorem after_density (h t : ℝ) : Density m (R.after hp h t) :=
  R.post_density hp (cell h t)

@[simp] theorem before_zero (h : ℝ) : R.before hp h 0 = p := by simp [before,interpolate]

theorem measurable_currents (τ h : ℝ) (j : J) : Measurable (R.currents hp τ h j) :=
  joint_interpolate h (f := fun n => R.flux hp (amplitude τ h) n j)
    (fun n => R.measurable_flux hp _ n j)

theorem vacuum (τ h : ℝ) (j : J) (w : ℝ × Y) (hz : R.after hp h w.1 w.2 = 0) :
    R.currents hp τ h j w = 0 :=
  current_vacuum (R.shifts hp (cell h w.1)) (R.pre_density hp _) _ _ hz

theorem production_nonneg (τ h : ℝ) (w : ℝ × Y) : 0 ≤ R.production hp τ h w :=
  cost_nonneg (p := Function.uncurry (R.after hp h))
    (fun v => (R.after_density hp h v.1).nonneg _) _ _

theorem measurable_production (τ h : ℝ) : Measurable (R.production hp τ h) :=
  Finset.measurable_sum _ fun j _ =>
    ((R.measurable_currents hp τ h j).pow_const 2).div (R.after_path hp h 0).measurable

variable [SigmaFinite m]

theorem integrable_currents (hh : 0 < h) (τ T : ℝ) (j : J) :
    Integrable (R.currents hp τ h j) (cylinder m T) :=
  integrable_interpolate (f := fun n => R.flux hp (amplitude τ h) n j) hh
    (fun n => R.measurable_flux hp _ n j) (fun n => R.integrable_flux hp _ n j) T

theorem integrable_production (hh : 0 < h) (τ T : ℝ) :
    Integrable (R.production hp τ h) (cylinder m T) := by
  refine integrable_interpolate
    (f := fun n => cost (R.post hp n) (R.flux hp (amplitude τ h) n)) hh
    (fun n => ?_) (R.integrable_cost hp _) T
  exact Finset.measurable_sum _ fun j _ =>
    ((R.measurable_flux hp _ n j).pow_const 2).div (R.post_density hp n).measurable

theorem prefix_entropy (hi : Integrable (boltz p) m) (hh : 0 < h)
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    H m (R.after hp h t) + τ * (∫ w, R.production hp τ h w ∂cylinder m t) ≤ H m p := by
  let r := amplitude τ h
  have hs := R.entropy_sum hp hi r (cell h t + 1)
  rw [pre_succ,R.stream.entropy (R.post_density hp _),variance hτ hh, mul_assoc] at hs
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hτ)) hs
  have hf := R.integrable_production hp hh τ t
  rw [cylinder] at hf ⊢
  rw [integral_prod _ hf]
  exact prefix_integral hh ht (R.loss_nonneg hp r)

end Rule

end
end JabinWang.JFA.Split
