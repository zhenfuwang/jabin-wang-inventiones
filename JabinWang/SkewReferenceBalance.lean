import JabinWang.SkewReferenceFlux
import JabinWang.SingularBalance

/-!
# The first-order source for a reference driven by a skew drift
-/

namespace JabinWang

open MeasureTheory Filter Inviscid SingularFlow
open Set (Icc Ioc Ico Ioo)
open Finset
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {ψ : Cell d → ℝ}

theorem reference_test (A : Potential d) (hp : RegularDensity p g c B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hψ : PeriodicTest ψ) (t σ : ℝ) :
    referenceRate A κ F (Function.curry p) e σ ψ t =
      (∫ x, source κ F f e p g (t,x) * ψ x ∂torusVolume d) -
        ∑ j, ∫ x, A.flux σ g t j x * cellPartial j ψ x ∂torusVolume d := by
  rw [referenceRate,spatial_test hp hC he hF hk hd hψ t 0,zero_mul,sub_zero]
  have hu := canonical_gradient (r := Function.curry p) (t := t) (hp.slices t).toTorusW11
  refine congrArg (_ - ·) (sum_congr rfl fun j _ => integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hu)] with x hx
  simp only [Potential.flux,Potential.act,hx]

theorem rate_interval (hp : RegularDensity p g c B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hb : LocallyIntegrable (source κ F f e p g) (cellTimeVolume d))
    (hψ : PeriodicTest ψ) (hst : s ≤ t) (σ : ℝ) :
    IntervalIntegrable (referenceRate A κ F (Function.curry p) e σ ψ) volume s t ∧
    (∫ v in s..t, referenceRate A κ F (Function.curry p) e σ ψ v) =
      (∫ v in s..t, ∫ x, source κ F f e p g (v,x) * ψ x ∂torusVolume d) -
        ∑ j, ∫ v in s..t, ∫ x, A.flux σ g v j x * cellPartial j ψ x ∂torusVolume d := by
  let G := fun (j : Fin d) (v : ℝ) => ∫ x, A.flux σ g v j x * cellPartial j ψ x ∂torusVolume d
  have ha (j) (_ : j ∈ univ) : IntervalIntegrable (G j) volume s t :=
    interval_pair (b := fun z => A.flux σ g z.1 j z.2) (ψ := cellPartial j ψ)
      (A.local_flux hp σ j) (hψ.partial j) hst
  have hi : IntervalIntegrable (fun v => ∑ j, G j v) volume s t := by
    rw [show (fun v => ∑ j, G j v) = ∑ j, G j by funext v; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum univ ha
  have hobs : referenceRate A κ F (Function.curry p) e σ ψ = fun v =>
      (∫ x, source κ F f e p g (v,x) * ψ x ∂torusVolume d) -
        ∑ j, G j v := funext fun v => reference_test A hp hC he hF hk hd hψ v σ
  rw [hobs]
  refine ⟨(interval_pair hb hψ hst).sub hi, ?_⟩
  rw [intervalIntegral.integral_sub (interval_pair hb hψ hst) hi,
    intervalIntegral.integral_finset_sum ha]

theorem InteriorReference.heat_balance (hp : RegularDensity p g c B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hb : LocallyIntegrable (source κ F f e p g) (cellTimeVolume d)) (hT : 0 < T)
    (h : InteriorReference A κ F (Function.curry p) e σ T) :
    A.Balance p (source κ F f e p g) g σ T := by
  intro φ hφ a b ha hab hb'
  have hc := cellObservation_continuous hp hφ
  rw [one_mul]
  exact (interior_interval (h _ hφ) hT hc (rate_interval (A := A) hp hC he hF hk hd hb hφ hT.le σ).1
    ha hab hb').trans (rate_interval (A := A) hp hC he hF hk hd hb hφ hab σ).2

end Skew

end

end JabinWang
