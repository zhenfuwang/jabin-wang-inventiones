import JabinWang.GreenVelocity
import JabinWang.ConvolutionStability
import JabinWang.Theorem1Vortex

/-!
# The advective equation (4) and its flux formulation on Sobolev slices
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Filter Set Inviscid
open scoped Topology ContDiff

noncomputable section

variable {r : ℝ → Cell 2 → ℝ} {T σ Γ c M s : ℝ} {φ : ℝ × Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar source σ Δr − u · ∇r, using the weak spatial derivatives
of the vorticity. The velocity is the ordinary Biot–Savart convolution. -/
def source (Γ : ℝ) (r : ℝ → Cell 2 → ℝ) (σ s : ℝ) (x : Cell 2) :=
  σ * (∑ j, canonicalHess r s (finProdFinEquiv (j, j)) x) -
    ∑ j, flow Γ (r s) j x * canonicalGrad r s j x

/-- The time derivative in the weak formulation, including its initial trace. -/
def timePair (r : ℝ → Cell 2 → ℝ) (T : ℝ) (φ : ℝ × Cell 2 → ℝ) :=
  (∫ s in (0 : ℝ)..T, ∫ x, r s x * deriv (fun q => φ (q, x)) s ∂torusVolume 2) +
    (∫ x, r 0 x * φ (0, x) ∂torusVolume 2)

/-- Equation (4) tested in space and time, with no positivity requirement. -/
def Equation4 (Γ : ℝ) (r : ℝ → Cell 2 → ℝ) (σ T : ℝ) : Prop :=
  ∀ φ : ℝ × Cell 2 → ℝ, ContDiff ℝ ∞ φ → SpacePeriodic φ → CompactTime T φ →
    timePair r T φ = -(∫ s in (0 : ℝ)..T, ∫ x, source Γ r σ s x * φ (s, x) ∂torusVolume 2)

/-- The conservative vorticity equation, meaningful for signed initial data. -/
def VorticityFlux (Γ : ℝ) (r : ℝ → Cell 2 → ℝ) (σ T : ℝ) : Prop :=
  ∀ φ : ℝ × Cell 2 → ℝ, ContDiff ℝ ∞ φ → SpacePeriodic φ → CompactTime T φ →
    timePair r T φ = -(∫ s in (0 : ℝ)..T,
      cellFluxAction (r s) (flow Γ (r s)) σ (fun x => φ (s, x)))

theorem slice_test (hc : ContDiff ℝ ∞ φ) (hp : SpacePeriodic φ) (s : ℝ) :
    PeriodicTest (fun x => φ (s, x)) := by
  refine ⟨hc.comp (contDiff_const.prodMk contDiff_id), fun b x => ?_⟩
  simpa [Prod.mk_add_mk] using hp b (s,x)

theorem source_pairing (Γ σ : ℝ) (hs : TorusSobolev (r s) M)
    {ψ : Cell 2 → ℝ} (hψ : PeriodicTest ψ) :
    cellFluxAction (r s) (flow Γ (r s)) σ ψ =
      ∫ x, source Γ r σ s x * ψ x ∂torusVolume 2 := by
  obtain ⟨D,hD⟩ := torusSobolev_iff.mp hs
  have hi := hs.1.first.1
  have hd : ∀ f, PeriodicTest f → (∫ x, (0 : ℝ) * f x ∂torusVolume 2) =
      -(∑ j, ∫ x, flow Γ (r s) j x * cellPartial j f x ∂torusVolume 2) := by
    intro f hf
    exact (by simp : (∫ x, (0 : ℝ) * f x ∂torusVolume 2) = 0).trans
      (flow_divergence Γ hi f hf).symm
  simpa only [kernelFields, source, mul_zero, add_zero] using
    (hD.canonical 0 0).flux_pairing (flow_integrable Γ hi) (integrable_const 0) hd σ hψ

theorem equation4_iff_flux (hT : 0 ≤ T)
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T), TorusSobolev (r s) M) :
    Equation4 Γ r σ T ↔ VorticityFlux Γ r σ T := by
  have he (φ : ℝ × Cell 2 → ℝ) (hc : ContDiff ℝ ∞ φ) (hp : SpacePeriodic φ) :
      (∫ s in (0 : ℝ)..T, cellFluxAction (r s) (flow Γ (r s)) σ (fun x => φ (s, x))) =
        ∫ s in (0 : ℝ)..T, ∫ x, source Γ r σ s x * φ (s, x) ∂torusVolume 2 := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hT, restrict_Ioc_eq_restrict_Icc]
    exact hs.mono fun s h => source_pairing _ _ h (slice_test hc hp s)
  constructor
  · intro h φ hc hp ht
    rw [he φ hc hp]
    exact h φ hc hp ht
  intro h φ hc hp ht
  rw [← he φ hc hp]
  exact h φ hc hp ht

theorem velocity_eq (Γ : ℝ) (e : OrthonormalBasis (Fin 2) ℝ E)
    (hp : ∀ b : Fin 2 → ℤ, Function.Periodic (r s) (fun i => (b i : ℝ))) :
    functionVelocity (biot Γ) 0 r e s = flow Γ (r s) := by
  funext i x
  rw [functionVelocity_coordinate e.orthonormal, flow,
    convolution_flip ((biot_integrable Γ).density i) hp]
  simp

theorem flux_iff_functionFlux (hT : 0 ≤ T)
    (e : OrthonormalBasis (Fin 2) ℝ E)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 T),
      ∀ b : Fin 2 → ℤ, Function.Periodic (r q) (fun i => (b i : ℝ))) :
    VorticityFlux Γ r σ T ↔ FunctionFluxEquation (biot Γ) 0 r e σ T := by
  have he (φ : ℝ × Cell 2 → ℝ) :
      (∫ s in (0 : ℝ)..T, cellFluxAction (r s)
        (functionVelocity (biot Γ) 0 r e s) σ (fun x => φ (s, x))) =
        ∫ s in (0 : ℝ)..T, cellFluxAction (r s) (flow Γ (r s)) σ (fun x => φ (s, x)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hT, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hs] with q hq
    rw [velocity_eq Γ e hq]
  simp only [VorticityFlux, timePair, FunctionFluxEquation, he]

theorem equation4_iff_functionFlux (hT : 0 ≤ T)
    (e : OrthonormalBasis (Fin 2) ℝ E)
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T), TorusSobolev (r s) M) :
    Equation4 Γ r σ T ↔ FunctionFluxEquation (biot Γ) 0 r e σ T :=
  (equation4_iff_flux hT hs).trans
    (flux_iff_functionFlux hT e (hs.mono fun _ h => h.1.periodic))

end

end SquareGreen

end JabinWang
