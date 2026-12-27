import JabinWang.InviscidConvolution
import JabinWang.InviscidAverageGradient
import JabinWang.ConvolutionStability
import JabinWang.TransportProduct

/-!
# The first order part of the reference equation

The transport identity uses the bounded weak gradient of the density
and the distributional divergence of the velocity. The diffusion term
is left in its first order weak form.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f D ψ : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {p : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {B c C : ℝ}

noncomputable def flowVelocity (e : Fin d → E) (F : Cell d → E) (K : Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (q : ℝ) (j : Fin d) (x : Cell d) :=
  ⟪F x, e j⟫ + cellConvolution (K j) (fun y => p (q, y)) x

noncomputable def flowDivergence (f D : Cell d → ℝ) (p : ℝ × Cell d → ℝ)
    (q : ℝ) (x : Cell d) := f x + cellConvolution D (fun y => p (q, y)) x

noncomputable def transportSource (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (p : ℝ × Cell d → ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) (z : ℝ × Cell d) :=
  -((∑ j, flowVelocity e F K p z.1 j z.2 * g z.1 j z.2) +
    p z * flowDivergence f D p z.1 z.2)

theorem flow_velocity_eq (he : Orthonormal ℝ e) (F : Cell d → E)
    (hk : IntegrableKernel K D) (hr : RegularDensity p g c B C) (q : ℝ) :
    functionVelocity K F (Function.curry p) e q = flowVelocity e F K p q := by
  funext j x
  rw [functionVelocity_coordinate he, flowVelocity, convolution_flip (hk.density j)
    (hr.slices q).periodic]
  rfl

theorem flow_velocity_integrable (hF : BoundedDivergence F f e)
    (hk : IntegrableKernel K D) (hr : RegularDensity p g c B C) (q : ℝ) (j : Fin d) :
    Integrable (flowVelocity e F K p q j) (torusVolume d) :=
  (hF.distributional.tests.integrable_inner measurable_id j).add
    (convolution_integrable (hk.density j) (hr.slices q).continuous.measurable
      (fun x => hr.bounded (q,x)))

theorem flow_divergence_integrable (hF : BoundedDivergence F f e)
    (hk : IntegrableKernel K D) (hr : RegularDensity p g c B C) (q : ℝ) :
    Integrable (flowDivergence f D p q) (torusVolume d) :=
  (hF.div_mem.integrable le_top).add (convolution_integrable hk.divergence
    (hr.slices q).continuous.measurable (fun x => hr.bounded (q,x)))

theorem flow_divergence (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hr : RegularDensity p g c B C) (q : ℝ) (hψ : PeriodicTest ψ) :
    (∫ x, flowDivergence f D p q x * ψ x ∂torusVolume d) =
      -(∑ j, ∫ x, flowVelocity e F K p q j x * cellPartial j ψ x ∂torusVolume d) := by
  have hm := (hr.slices q).continuous.measurable
  have hb (x) := hr.bounded (q,x)
  have hi (j) : Integrable (fun x => ⟪F x,e j⟫ * cellPartial j ψ x) (torusVolume d) :=
    hF.distributional.tests.integrable_term measurable_id hψ j
  have hu (j) := (hψ.partial j).integrable_mul_right
    (convolution_integrable (hk.density j) hm hb)
  simp only [flowDivergence, flowVelocity, add_mul,
    integral_add (hψ.integrable_mul_right (hF.div_mem.integrable le_top))
      (hψ.integrable_mul_right (convolution_integrable hk.divergence hm hb)),
    integral_add (hi _) (hu _), sum_add_distrib,
    hF.distributional.externalField.divergence ψ hψ, convolution_divergence hk hm hb hψ, neg_add]

theorem flux_source_pair (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : IntegrableKernel K D) (hr : RegularDensity p g c B C) (q σ : ℝ)
    (hψ : PeriodicTest ψ) :
    cellFluxAction (fun x => p (q,x)) (functionVelocity K F (Function.curry p) e q) σ ψ =
      (∫ x, transportSource e F f K D p g (q,x) * ψ x ∂torusVolume d) -
        σ * ∑ j, ∫ x, g q j x * cellPartial j ψ x ∂torusVolume d := by
  have hq := hr.slices q
  have hpair := bounded_transport_pairing (G := g q) hq.periodic hq.continuous.measurable
    hq.measurable hq.locally_integrable hq.local_grad hq.weak_cover
    (show 0 ≤ B from (norm_nonneg _).trans (hr.bounded (q,0))) (abs_nonneg C)
    (ae_of_all _ fun x => hr.bounded (q,x))
    (fun j => ae_of_all _ fun x => (hq.bound j x).trans (le_abs_self _))
    (flow_velocity_integrable hF hk hr q) (flow_divergence_integrable hF hk hr q)
    (fun _ => flow_divergence hF hk hr q) hψ
  have hd (j) := hq.weak j _ (hψ.partial j)
  rw [flow_velocity_eq he F hk hr, cellFluxAction, sum_add_distrib, hpair, ← mul_sum]
  simp only [transportSource, neg_mul, integral_neg, hd, sum_neg_distrib, mul_neg,
    sub_neg_eq_add]

end JabinWang.Inviscid
