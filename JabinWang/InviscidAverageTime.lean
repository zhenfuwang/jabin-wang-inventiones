import JabinWang.TimeAverage
import JabinWang.SliceDerivatives
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Time differentiation of Steklov averages

Continuity of the density gives an ordinary derivative of each
averaged time slice. This avoids assuming a time derivative of the
original solution in any space of functions.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {p : ℝ × Cell d → ℝ} {C c h : ℝ}

noncomputable def timeQuotient (h : ℝ) (p : ℝ × Cell d → ℝ) (z : ℝ × Cell d) :=
  h⁻¹ * (p (z.1 + h, z.2) - p z)

theorem quotient_continuous (hp : Continuous p) (h : ℝ) : Continuous (timeQuotient h p) := by
  unfold timeQuotient
  fun_prop

theorem timeQuotient_bound (hb : ∀ z, ‖p z‖ ≤ C) (h : ℝ) (z : ℝ × Cell d) :
    ‖timeQuotient h p z‖ ≤ ‖h⁻¹‖ * (C + C) := by
  rw [timeQuotient, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))
    (norm_nonneg _)

theorem average_lower (hp : Continuous p) (hl : ∀ z, c ≤ p z) (hh : 0 < h)
    (z : ℝ × Cell d) : c ≤ timeAverage h p z := by
  have hc : Continuous (fun s : ℝ => p (z.1 + s, z.2)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on hh.le
    (intervalIntegrable_const (μ := volume) (c := c)) (hc.intervalIntegrable (μ := volume) 0 h) (fun s _ => hl _)
  rw [timeAverage, le_inv_mul_iff₀ hh]
  simpa using hi

theorem average_derivative (hp : Continuous p) (h q : ℝ) (x : Cell d) :
    HasDerivAt (fun u => timeAverage h p (u, x)) (timeQuotient h p (q, x)) q := by
  let F := fun u => ∫ s in (0 : ℝ)..u, p (s, x)
  have hc : Continuous (fun s => p (s, x)) := by fun_prop
  have hd (u) : HasDerivAt F (p (u, x)) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : (fun u => timeAverage h p (u, x)) = fun u => h⁻¹ * (F (u + h) - F u) := by
    funext u
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 u) (hc.intervalIntegrable (μ := volume) u (u + h))
    simp only [timeAverage, intervalIntegral.integral_comp_add_left (fun t => p (t, x)),
      add_zero, F, ← ha, add_sub_cancel_left]
  rw [he]
  have ha := (hd (q + h)).comp q ((hasDerivAt_id' q).add_const h)
  simpa only [Function.comp_def, mul_one, timeQuotient] using
    (ha.sub (hd q)).const_mul h⁻¹

theorem average_weak_time (hp : Continuous p) (h : ℝ) :
    WeakPartial (cellTimeVolume d) (timeAverage h p) (timeQuotient h p) (1, 0) := by
  refine weakPartial_time_of_slices (timeAverage_continuous hp h).locallyIntegrable
    (quotient_continuous hp h).locallyIntegrable (ae_of_all _ fun x ψ hψ hs => ?_)
  have hv : Continuous (fun u => timeAverage h p (u, x)) :=
    (timeAverage_continuous hp h).comp (continuous_id.prodMk continuous_const)
  have hu : Continuous (fun u => timeQuotient h p (u, x)) :=
    (quotient_continuous hp h).comp (continuous_id.prodMk continuous_const)
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun u => average_derivative hp h u x)
    (fun u => (hψ.differentiable (by simp) u).hasDerivAt)
    ((hv.mul (hψ.continuous_deriv (by simp))).integrable_of_hasCompactSupport hs.deriv.mul_left)
    ((hu.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hv.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left)

end JabinWang.Inviscid
