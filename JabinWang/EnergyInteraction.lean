import JabinWang.EnergyTransport
import JabinWang.EnergyYoung

/-!
# The quadratic transport estimate with integrable interaction and divergence
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

open RelativeFlow

variable {d : ℕ} {B C B' C' τ σ L M R : ℝ} {p q f g a : Cell d → ℝ}
  {V W P Q : Fin d → Cell d → ℝ}

variable {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}

noncomputable def kernelCost (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (B C : ℝ) : ℝ :=
  (∑ j, normOne (K j) * C) + normOne D * B

theorem div_term (hp : Slice p P B C)
    (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ M) :
    -(∫ x, f x * p x ^ 2 ∂torusVolume d) ≤ M * ∫ x, p x ^ 2 ∂torusVolume d := by
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hp.square_integrable.const_mul M)
  filter_upwards [hb] with x hx
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

theorem kernel_term (hp : Slice p P B C) (hq : Slice q Q B' C')
    (hk : IntegrableKernel K D) :
    -(∫ x, adv q Q (fun j => cellConvolution (K j) p) (cellConvolution D p) x *
      p x ∂torusVolume d) ≤ kernelCost K D B' C' * ∫ x, p x ^ 2 ∂torusVolume d := by
  have hi (j) (_ : j ∈ univ) : Integrable
      (fun x => cellConvolution (K j) p x * Q j x * p x) (torusVolume d) :=
    hp.value.weighted ((hq.grad j).weighted (convolution_L1 (hk.density j) hp.integrable))
  have hj := hp.value.weighted (hq.value.weighted (convolution_L1 hk.divergence hp.integrable))
  have he (x) : adv q Q (fun j => cellConvolution (K j) p) (cellConvolution D p) x * p x =
      (∑ j, cellConvolution (K j) p x * Q j x * p x) + cellConvolution D p x * q x * p x := by
    rw [adv,add_mul,sum_mul,mul_comm (q x)]
  simp_rw [he]
  rw [integral_add (integrable_finset_sum _ hi) hj,integral_finset_sum _ hi,neg_add,
    ← sum_neg_distrib,kernelCost,add_mul,sum_mul]
  refine add_le_add (sum_le_sum fun j _ => ?_) ?_
  · exact (neg_le_abs _).trans (convolution_pair (hk.density j) hp.value (hq.bound j))
  · exact (neg_le_abs _).trans (convolution_pair hk.divergence hp.value hq.upper)

theorem transport_bound (hp : Slice p P B C) (hq : Slice q Q B' C')
    (hv : Divergence V f) (hw : Divergence W g) (hk : IntegrableKernel K D)
    (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ M)
    (hV : ∀ j x, V j x - W j x = cellConvolution (K j) (fun y => p y - q y) x)
    (hD : ∀ x, f x - g x = cellConvolution D (fun y => p y - q y) x) :
    2 * (∫ x, (-adv p P V f x - -adv q Q W g x) * (p x - q x) ∂torusVolume d) ≤
      (M + 2 * kernelCost K D B' C') * ∫ x, (p x - q x) ^ 2 ∂torusVolume d := by
  have h := hp.difference hq hv hw
  dsimp only at h
  have h₁ := div_term (hp.sub hq) hb
  have h₂ := kernel_term (hp.sub hq) hq hk
  rw [h,show (fun j x => V j x - W j x) = _ from funext fun j => funext (hV j),
    show (fun x => f x - g x) = _ from funext hD]
  linarith only [h₁,h₂]

end FlowEnergy

end JabinWang
