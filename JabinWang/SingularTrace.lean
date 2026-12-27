import JabinWang.SingularFlux
import JabinWang.EnergyDissipation
import JabinWang.EnergySelection

/-!
# Canonical weak gradients of the original representatives across time
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace SingularFlow
open Inviscid

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {κ : KernelDistribution d}
  {s t T τ σ c b B C B' C' M L : ℝ}
  {r v : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p q : ℝ × Cell d → ℝ} {P Q : ℝ → Fin d → Cell d → ℝ}

open FlowEnergy

theorem selected_reference (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) :
    W1Reference (Function.curry p) T c B C := by
  have hs := hp.regular hC
  refine ⟨hp.continuous.measurable,hp.periodic _,hp.mass _,ae_of_all _ fun s =>
    ae_of_all _ fun x => hp.lower (s,x),ae_of_all _ fun s => ?_,
    (norm_nonneg _).trans (hp.bounded 0),hC⟩
  exact ⟨ae_of_all _ fun x => hp.bounded (s,x),_,(hs.slices s).toTorusW11,
    fun j => ae_of_all _ ((hs.slices s).bound j)⟩

theorem selected_interior (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (h : CompactFluxEquation κ F (Function.curry p) e σ T) :
    InteriorFluxEquation κ F (Function.curry p) e σ T :=
  interior (selected_reference hp hC) hT h

theorem gradient_eq (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ j,
      spatialGradient p t j =ᵐ[volume] canonicalGrad r t j := by
  filter_upwards [hp.agree] with t ht
  intro j
  have he := canonicalGrad_congr (v := Function.curry p) (r := r) (s := t) ht
  rw [← he]
  exact (canonical_gradient (r := Function.curry p) (t := t)
    (((hp.regular hC).slices t).toTorusW11) j).symm

theorem gradient_gap_eq (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C)
    (hq : SelectedDensity v q T b B' C') (hC' : 0 ≤ C') :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), gradientGap (spatialGradient p t) (spatialGradient q t) =
      gradientGap (canonicalGrad r t) (canonicalGrad v t) := by
  filter_upwards [gradient_eq hp hC,gradient_eq hq hC'] with t ht ht'
  refine sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ht j),ae_restrict_of_ae (ht' j)] with x hx hx'
  exact congrArg (fun a : ℝ => a^2) (congrArg₂ (· - ·) hx hx')

theorem integrated_eq (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C)
    (hq : SelectedDensity v q T b B' C') (hC' : 0 ≤ C') (ht : t ∈ Icc 0 T) :
    integratedGap (spatialGradient p) (spatialGradient q) t =
      integratedGap (canonicalGrad r) (canonicalGrad v) t := by
  apply intervalIntegral.integral_congr_ae_restrict
  rw [Set.uIoc_of_le ht.1,restrict_Ioc_eq_restrict_Icc]
  exact ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right ht.2) le_rfl)
    (gradient_gap_eq hp hC hq hC')

theorem integrated_finite (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C)
    (hq : SelectedDensity v q T b B' C') (hC' : 0 ≤ C') (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => gradientGap (canonicalGrad r s) (canonicalGrad v s))
      volume 0 T := by
  have hi := gap_integrable (hp.regular hC) (hq.regular hC') hT
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hi ⊢
  exact hi.integrable.congr (gradient_gap_eq hp hC hq hC')

end SingularFlow

end JabinWang
