import JabinWang.ExistenceResidual
import JabinWang.ExistenceRecovery
import JabinWang.WeakTimeBalance

/-!
# Probability mass from the weak evolution equation
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)

theorem mass_of_time (hT : 0 ≤ T) {v : Population N d T}
    (h : ∀ r : ℝ → ℝ, ContDiff ℝ ∞ r → r T = 0 →
      r 0 + (∫ z, v.p z * deriv r z.1 ∂region N d T) = 0) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), slice (base N d) v.p s = 1 := by
  have hi : IntegrableOn (slice (base N d) v.p) (Ioc 0 T) := v.mass.integral_prod_left
  have hj : IntegrableOn (fun _ => (1 : ℝ)) (Ioc 0 T) := integrable_const _
  apply ae_eq_of_integral_contDiff_smul_eq hi.locallyIntegrable hj.locallyIntegrable
  intro g hg _
  let η (s : ℝ) := ∫ q in s..T, g q
  have hd (s : ℝ) : HasDerivAt η (-g s) s :=
    intervalIntegral.integral_hasDerivAt_left (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  have he : deriv η = fun s => -g s := funext fun s => (hd s).deriv
  have hc : ContDiff ℝ ∞ η := by
    rw [contDiff_infty_iff_deriv, he]
    exact ⟨fun s => (hd s).differentiableAt, hg.neg⟩
  have hh := h η hc (by simp [η])
  rw [he] at hh
  simp only [mul_neg, integral_neg, η, intervalIntegral.integral_of_le hT,
    integral_time_mul v.mass hg.continuous, ← sub_eq_add_neg, sub_eq_zero] at hh
  simpa only [smul_eq_mul, mul_one, mul_comm] using hh.symm

theorem mass_ae (P : Initial N d) (hT : 0 ≤ T) {v : Population N d T}
    (h : ∀ u, L.residual P u v = 0) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), slice (base N d) v.p s = 1 := by
  refine mass_of_time hT fun r hr ht => ?_
  rw [← L.residual_time P hr ht]
  exact h _

end System

end JabinWang.Existence
