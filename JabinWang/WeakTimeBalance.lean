import JabinWang.TimePrimitive
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recovering traces from the distributional equation in time

For a fixed spatial test, let `p` be its pairing with the density and
`A` the integrated right hand side of the equation. Test in time by
the backward primitive of a smooth function. Fubini and the fundamental
lemma of the calculus of variations recover the endpoint identity a.e.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- The initial value is encoded by subtracting `p 0` inside the weak
time derivative. Equivalently it contributes the boundary term at zero.
The integrable source has primitive `A`. -/
def WeakTimeBalance (p A : ℝ → ℝ) (t : ℝ) : Prop :=
  IntervalIntegrable p volume 0 t ∧ ∃ w : ℝ → ℝ, IntervalIntegrable w volume 0 t ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 t), A s = ∫ q in (0 : ℝ)..s, w q) ∧
    ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η t = 0 →
      (∫ q in (0 : ℝ)..t, (p q - p 0) * deriv η q) = -(∫ q in (0 : ℝ)..t, w q * η q)

/-- Endpoint identity for almost every time. There is no assumption on
the value of the pairing at the final time. -/
theorem WeakTimeBalance.endpoints {p A : ℝ → ℝ} {t : ℝ}
    (h : WeakTimeBalance p A t) (ht : 0 ≤ t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), p s - p 0 = A s := by
  obtain ⟨hp, w, hw, hA, htest⟩ := h
  let W (s : ℝ) := ∫ q in (0 : ℝ)..s, w q
  have hW := intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc
  rw [uIcc_of_le ht] at hW
  have hi : Integrable W (volume.restrict (Ioc 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hW.intervalIntegrable_of_Icc ht)
  have hj : Integrable (fun q => p q - p 0) (volume.restrict (Ioc 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hp.sub intervalIntegrable_const)
  have heq : ∀ᵐ s ∂volume.restrict (Ioc 0 t), p s - p 0 = W s := by
    apply ae_eq_of_integral_contDiff_smul_eq hj.locallyIntegrable hi.locallyIntegrable
    intro g hg _
    let η (s : ℝ) := ∫ q in s..t, g q
    have hd (s : ℝ) : HasDerivAt η (-g s) s :=
      intervalIntegral.integral_hasDerivAt_left (hg.continuous.intervalIntegrable _ _)
        (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
    have hd' : deriv η = fun s => -g s := funext fun s => (hd s).deriv
    have hc : ContDiff ℝ ∞ η := by
      rw [contDiff_infty_iff_deriv, hd']
      exact ⟨fun s => (hd s).differentiableAt, hg.neg⟩
    have hh := htest η hc (by simp [η])
    rw [hd'] at hh
    simp only [mul_neg, intervalIntegral.integral_neg, neg_inj] at hh
    have hswap := integral_past_future ht hw (hg.continuous.intervalIntegrable _ _)
    have he : (∫ s in (0 : ℝ)..t, (p s - p 0) * g s) =
        ∫ s in (0 : ℝ)..t, W s * g s := hh.trans hswap.symm
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht] at he
    simpa only [smul_eq_mul, mul_comm] using he
  rw [restrict_Ioc_eq_restrict_Icc] at heq
  filter_upwards [heq, hA] with s hs ha
  exact hs.trans ha.symm

end JabinWang
