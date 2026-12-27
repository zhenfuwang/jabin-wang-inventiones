import JabinWang.RelativeProduction
import JabinWang.RelativeKernel
import JabinWang.RelativeGrowth
import JabinWang.TorusFlux

/-!
# Relative entropy production under the assumptions on the singular kernel
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc)
open scoped ENNReal Topology RealInnerProductSpace

namespace RelativeFlow

variable {d : ℕ} {c b C G τ σ K L : ℝ} {p q f g A B : Cell d → ℝ}
  {P Q V W : Fin d → Cell d → ℝ}
  {κ : KernelDistribution d} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {u v : ℝ → Cell d → ℝ} {t T M : ℝ}

theorem estimate (hp : State p P c C) (hq : State q Q b G)
    (hv : Divergence V f) (hw : Divergence W g)
    (ha : Divergence (flux p P V τ) A) (hb : Divergence (flux q Q W σ) B)
    (hτ : 0 < τ) (κ : KernelDistribution d)
    (hV : ∀ i x, |V i x - W i x| ≤ negativeNorm κ * ∑ j, distance (P j) (Q j))
    (hD : ∀ x, |f x - g x| ≤ negativeNorm (kernelDiv κ) * ∑ j, distance (P j) (Q j)) :
    (∫ x, rate p q A B x ∂torusVolume d) ≤
      growth κ τ (G / b) * (densityKL (torusVolume d) p q).toReal +
        d * viscosityRate σ τ (G / b) := by
  rw [identity hp hq hv hw ha hb, sub_eq_add_neg]
  have hv' := sum_le_sum (s := univ) fun j _ =>
    production_le hp hq hv hw hτ σ j (hV j)
  refine (add_le_add hv' (divergence_le hp hq hD)).trans
    (sum_bound κ hτ σ (zero_le_one.trans hq.ratio_ge_one) (distance_nonneg _ _)
      (hp.pinsker hq) (moment p q P Q) ?_)
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => hp.gradient_gap hq j)

noncomputable def driftDiv (κ : KernelDistribution d) (f p : Cell d → ℝ) (x : Cell d) : ℝ :=
  f x + kernelConvolution (kernelDiv κ) () p x

/-- The rough common field cancels before either negative norm is used. -/
theorem slice_estimate (hp : State (u t) P c C) (hq : State (v t) Q b G)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hτ : 0 < τ)
    (hv : Divergence (torusVelocity κ F u e t) (driftDiv κ f (u t)))
    (hw : Divergence (torusVelocity κ F v e t) (driftDiv κ f (v t)))
    (ha : Divergence (flux (u t) P (torusVelocity κ F u e t) τ) A)
    (hb : Divergence (flux (v t) Q (torusVelocity κ F v e t) σ) B) :
    (∫ x, rate (u t) (v t) A B x ∂torusVolume d) ≤
      growth κ τ (G / b) * (densityKL (torusVolume d) (u t) (v t)).toReal +
        d * viscosityRate σ τ (G / b) := by
  refine estimate hp hq hv hw ha hb hτ κ ?_ ?_
  · intro i x
    simpa [torusVelocity,inner_add_left,sum_inner,real_inner_smul_left,
      orthonormal_iff_ite.mp he] using
      hk.convolution_gap i hp.toTorusW11 hq.toTorusW11 x
  · intro x
    simpa [driftDiv] using hd.convolution_gap () hp.toTorusW11 hq.toTorusW11 x

end RelativeFlow

end JabinWang
