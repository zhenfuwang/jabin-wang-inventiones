import JabinWang.InviscidSmoothLog
import JabinWang.SmoothReferenceFlux

/-!
# The single-particle logarithmic equation

The row mean contains both the velocity and its divergence.
Reflection on the torus identifies them with the two distributional
convolutions in the expanded reference equation.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real Set Finset FirstOrder
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {σ t c q : ℝ}

theorem rowMean_eq (hk : IntegrableKernel K D) (hr : PeriodicTest (r q))
    (hs : ScoreSlice (r q) (g q)) (x : Cell d) :
    rowMean K D r g (q, x) =
      (∑ j, functionKernel K j (fun y => r q (x - y)) * g q j x) +
        kernelDiv (functionKernel K) () (fun y => r q (x - y)) := by
  let u := fun y => (∑ j, K j y * r q (x - y) * g q j x) + D y * r q (x - y)
  have ht := hr.reflect x
  have hu (b : Fin d → ℤ) : Function.Periodic u (fun j => (b j : ℝ)) := by
    intro y
    have hp := ht.2 b y
    dsimp only at hp
    simp only [u, hk.periodic _ b y, hk.divergence.periodic b y, hp]
  have hi (j) : Integrable (fun y => K j y * r q (x - y) * g q j x) (torusVolume d) :=
    (ht.integrable_mul_right (hk.integrable j)).mul_const _
  unfold rowMean
  rw [hs.change, hk.divergence.action _ ht]
  refine Eq.trans ?_ ((integral_cell_sub hu x).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [u, pairField, sub_sub_cancel, mul_add, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro j _
      ring
    · ring
  · unfold u
    rw [integral_add (integrable_finset_sum univ fun j _ => hi j)
      (ht.integrable_mul_right hk.divergence.integrable),
      integral_finset_sum univ fun j _ => hi j]
    simp only [functionKernel, integral_mul_const]

private theorem log_equation {a b v h u σ l : ℝ} (hu : 0 < u)
    (he : a = σ * b - (v * u + u * h)) :
    a / u - σ * (b / u - l) = σ * l - v - h := by
  rw [he]
  field_simp [hu.ne']
  ring

theorem smooth_log_source (hr : SmoothReference r t c) (hc : 0 < c)
    (he : Orthonormal ℝ e) (hk : IntegrableKernel K D)
    (heq : PointwiseReferenceEquation (functionKernel K) F f r e σ t) :
    ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d,
      heatOperator σ (safeLog c r) (q, x) =
        logSource e F f K D σ r (testGradient (safeLog c r)) (q, x) := by
  filter_upwards [heq, ae_restrict_mem measurableSet_Icc] with q hq hqt
  have hp (y) := hc.trans_le (hr.lower q hqt y)
  have hg := safeLog_grad hr hc hqt
  have hs : ScoreSlice (r q) (testGradient (safeLog c r) q) := by
    rw [hg]
    exact smooth_slice (hr.slice q) hp (hr.mass q hqt)
  filter_upwards [hq] with x hx
  have hv :
      (∑ j, (⟪F x, e j⟫ + functionKernel K j (fun y => r q (x - y))) * cellPartial j (r q) x) =
      (∑ j, (⟪F x, e j⟫ + functionKernel K j (fun y => r q (x - y))) *
        logScore (r q) j x) * r q x := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [logScore_eq (hr.slice q) hp, mul_assoc, div_mul_cancel₀ _ (hp x).ne']
  rw [hv] at hx
  rw [heatOperator, safeLog_time hr hc hqt, safeLog_lap hr hc hqt,
    log_equation (hp x) hx, logSource, power_eq he, rowMean_eq hk (hr.slice q) hs]
  simp only [gradientVector, hg, inner_sum, real_inner_smul_right, add_mul, sum_add_distrib]
  simp only [mul_comm]
  ring

end JabinWang.Inviscid
