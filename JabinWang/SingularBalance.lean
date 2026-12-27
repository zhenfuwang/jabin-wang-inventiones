import JabinWang.SingularSource
import JabinWang.EnergyDissipation

/-!
# Exact balance of the squared distance for two distributional flux equations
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

theorem spatial_test (hp : RegularDensity p P c B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hψ : PeriodicTest ψ) (t σ : ℝ) :
    flux κ F (Function.curry p) e σ ψ t =
      (∫ x, source κ F f e p P (t,x) * ψ x ∂torusVolume d) -
        σ * ∑ j, ∫ x, P t j x * cellPartial j ψ x ∂torusVolume d := by
  have hu := Slice.of_regular hp t
  have hv := velocity_divergence hu hC he hF hk hd
  have hpair := (hu.adv_divergence hv).test ψ hψ
  have hw (j) := hu.weak j _ (hψ.partial j)
  have heq : torusVelocity κ F (Function.curry p) e t =
      velocity κ F e (fun x => p (t,x)) := funext fun j => funext fun x =>
    velocity_eq he _ _ _ _ j x
  unfold flux
  rw [heq,cellFluxAction,sum_add_distrib,← mul_sum]
  simp only [show Function.curry p t = (fun x => p (t,x)) from rfl,
    source,neg_mul,integral_neg,hpair,neg_neg,hw,
    sum_neg_distrib,mul_neg,sub_neg_eq_add]

theorem flux_interval (hp : RegularDensity p P c B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hb : LocallyIntegrable (source κ F f e p P) (cellTimeVolume d))
    (hψ : PeriodicTest ψ) (hst : s ≤ t) (σ : ℝ) :
    IntervalIntegrable (flux κ F (Function.curry p) e σ ψ) volume s t ∧
    (∫ v in s..t, flux κ F (Function.curry p) e σ ψ v) =
      (∫ v in s..t, ∫ x, source κ F f e p P (v,x) * ψ x ∂torusVolume d) -
        σ * ∑ j, ∫ v in s..t, ∫ x, P v j x * cellPartial j ψ x ∂torusVolume d := by
  let G := fun (j : Fin d) (v : ℝ) => ∫ x, P v j x * cellPartial j ψ x ∂torusVolume d
  have ha (j) (_ : j ∈ univ) : IntervalIntegrable (G j) volume s t :=
    interval_pair (b := fun z => P z.1 j z.2) (ψ := cellPartial j ψ)
      (hp.local_grad j) (hψ.partial j) hst
  have hi : IntervalIntegrable (fun v => ∑ j, G j v) volume s t := by
    rw [show (fun v => ∑ j, G j v) = ∑ j, G j by funext v; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum univ ha
  have hobs : flux κ F (Function.curry p) e σ ψ = fun v =>
      (∫ x, source κ F f e p P (v,x) * ψ x ∂torusVolume d) -
        σ * ∑ j, G j v := funext fun v => spatial_test hp hC he hF hk hd hψ v σ
  rw [hobs]
  refine ⟨(interval_pair hb hψ hst).sub (hi.const_mul σ), ?_⟩
  rw [intervalIntegral.integral_sub (interval_pair hb hψ hst) (hi.const_mul σ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum ha]

theorem heat_balance (hp : RegularDensity p P c B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hb : LocallyIntegrable (source κ F f e p P) (cellTimeVolume d)) (hT : 0 < T)
    (h : InteriorFluxEquation κ F (Function.curry p) e σ T) :
    HeatBalance p (source κ F f e p P) P σ T := by
  intro φ hφ a b ha hab hb'
  have hc := cellObservation_continuous hp hφ
  exact (interior_interval (h _ hφ) hT hc (flux_interval hp hC he hF hk hd hb hφ hT.le σ).1
    ha hab hb').trans (flux_interval hp hC he hF hk hd hb hφ hab σ).2

noncomputable def derivative (κ : KernelDistribution d) (F : Cell d → E) (f : Cell d → ℝ)
    (e : Fin d → E) (p q : ℝ × Cell d → ℝ) (P Q : ℝ → Fin d → Cell d → ℝ) (τ σ t : ℝ) :=
  2 * work p q (source κ F f e p P) (source κ F f e q Q) P Q τ σ t

theorem energy_balance (a : OrthonormalBasis (Fin d) ℝ E)
    (hp : RegularDensity p P c B C) (hq : RegularDensity q Q b B' C') (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hF : BoundedDivergence F f a) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hT : 0 < T) (he : InteriorFluxEquation κ F (Function.curry p) a τ T)
    (he' : InteriorFluxEquation κ F (Function.curry q) a σ T) :
    IntegralBalance (energy p q) (derivative κ F f a p q P Q τ σ) T := by
  have hn := norm_le_sum_abs_inner_of_expansion a.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (a.sum_repr' v).symm)
  have hi := hF.distributional.tests.integrable_norm measurable_id hF.measurable hn
  obtain ⟨_,ha⟩ := control a hp hC hF hk hd
  obtain ⟨_,hz⟩ := control a hq hC' hF hk hd
  exact balance hp hq ha hz hi
    (heat_balance hp hC a.orthonormal hF hk hd ha.locally_integrable hT he)
    (heat_balance hq hC' a.orthonormal hF hk hd hz.locally_integrable hT he') hT

end SingularFlow

end JabinWang
