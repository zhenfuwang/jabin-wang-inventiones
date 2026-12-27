import JabinWang.SingularObservation

/-!
# The time balance for a general smooth space-time test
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

  {φ : ℝ × Cell d → ℝ}
theorem time_product (hp : Continuous p) (hφ : ContDiff ℝ ∞ φ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (s : ℝ) :
    observe p (testTime (fun z => φ z * η z.1)) s =
      observe p (testTime φ) s * η s + observe p φ s * deriv η s := by
  have h₁ := cell_integrable (((hp.mul (testTime_continuous hφ)).comp
    ((continuous_const (y := s)).prodMk continuous_id)).mul continuous_const (g := fun _ => η s))
  have h₂ := cell_integrable (((hp.mul hφ.continuous).comp
    ((continuous_const (y := s)).prodMk continuous_id)).mul continuous_const (g := fun _ => deriv η s))
  dsimp only [Function.comp_apply, id] at h₁ h₂
  rw [observe, observe, observe, ← integral_mul_const, ← integral_mul_const,
    ← integral_add h₁ h₂]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hd : DifferentiableAt ℝ (fun u => φ (u,x)) s :=
    ((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s)
  change p (s,x) * deriv ((fun u => φ (u,x)) * η) s =
    p (s,x) * deriv (fun u => φ (u,x)) s * η s + p (s,x) * φ (s,x) * deriv η s
  rw [deriv_mul hd (hη.differentiable (by simp) s)]
  ring

theorem periodic_slice (hφ : ContDiff ℝ ∞ φ) (hper : SpacePeriodic φ) (s : ℝ) :
    PeriodicTest (fun x => φ (s,x)) := by
  refine ⟨hφ.comp (contDiff_const.prodMk contDiff_id), fun b x => ?_⟩
  simpa only [Prod.mk_add_mk, add_zero] using hper b (s,x)

theorem moving_balance (hp : Continuous p) (hT : 0 ≤ T)
    (hφ : ContDiff ℝ ∞ φ) (hper : SpacePeriodic φ)
    (h : CompactFluxEquation κ F (Function.curry p) e σ T)
    (hi : IntervalIntegrable (movingFlux κ F e p σ φ) volume 0 T) :
    InteriorBalance (observe p φ)
      (fun s => observe p (testTime φ) s + movingFlux κ F e p σ φ s) T := by
  intro η hη
  have he := h (fun z => φ z * η z.1) (hφ.mul (hη.smooth.comp contDiff_fst))
    (fun b z => by simp only [Prod.fst_add, add_zero, hper b z]) (hη.product φ)
  have ht : IntervalIntegrable (observe p (testTime φ)) volume 0 T :=
    (observe_continuous hp (testTime_continuous hφ) T).intervalIntegrable_of_Icc hT
  have hu : IntervalIntegrable (observe p φ) volume 0 T :=
    (observe_continuous hp hφ.continuous T).intervalIntegrable_of_Icc hT
  have hc := hη.smooth.continuous_deriv (by simp)
  have hd := hc.intervalIntegrable (μ := volume) 0 T
  have hv := hη.smooth.continuous.continuousOn (s := Set.uIcc 0 T)
  change (∫ s in (0 : ℝ)..T, observe p (testTime (fun z => φ z * η z.1)) s) +
    (∫ x, p (0,x) * (φ (0,x) * η 0) ∂torusVolume d) =
    -(∫ s in (0 : ℝ)..T, cellFluxAction (Function.curry p s)
      (torusVelocity κ F (Function.curry p) e s) σ (fun x => φ (s,x) * η s)) at he
  simp only [time_product hp hφ hη.smooth, ← mul_assoc, integral_mul_const,
    flux_mul (periodic_slice hφ hper _)] at he
  rw [intervalIntegral.integral_add (ht.mul_continuousOn hv) (hu.mul_continuousOn hc.continuousOn)] at he
  simp only [sub_mul, add_mul]
  rw [intervalIntegral.integral_sub (hu.mul_continuousOn hc.continuousOn) (hd.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.smooth.differentiable (by simp) x)
      hd, hη.terminal, intervalIntegral.integral_add (ht.mul_continuousOn hv) (hi.mul_continuousOn hv)]
  unfold observe movingFlux at *
  linarith only [he]

end SingularFlow

end JabinWang
