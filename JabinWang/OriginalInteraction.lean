import JabinWang.SignedSlice

/-!
# Distributional rates on the original density representatives
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder

/-- Both terms use only the given densities, their canonical weak
derivatives, and the prescribed distributional kernels. -/
noncomputable def interactionVelocity (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (κ : KernelDistribution d) (r : ℝ → Cell d → ℝ) (s : ℝ) : ℝ :=
  velocityDifference (particleSlice ρ s) κ (r s) (canonicalGrad r s)

noncomputable def interactionDivergence (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (κ : KernelDistribution d) (r : ℝ → Cell d → ℝ) (s : ℝ) : ℝ :=
  divergenceDifference (particleSlice ρ s) κ (r s)

noncomputable def interactionSigned (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (κ : KernelDistribution d) (r : ℝ → Cell d → ℝ) (s : ℝ) : ℝ :=
  -interactionVelocity ρ κ r s - interactionDivergence ρ κ r s

theorem velocityDifference_congr {a b : Cell d → ℝ} {g g' : Fin d → Cell d → ℝ}
    (ha : a =ᵐ[volume] b) (hg : ∀ j, g j =ᵐ[volume] g' j)
    (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) (κ : KernelDistribution d) :
    velocityDifference (particleSlice ρ s) κ a g = velocityDifference (particleSlice ρ s) κ b g' := by
  refine congrArg (· / (N:ℝ)) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_)
  have hs : (fun z => RelativeFlow.score a g j (z.2 i)) =ᵐ[particleSlice ρ s]
      (fun z => RelativeFlow.score b g' j (z.2 i)) := by
    filter_upwards [particleSlice_spatial_ae ρ s i ha,particleSlice_spatial_ae ρ s i (hg j)]
      with z hz hz'
    simp only [RelativeFlow.score,hz,hz']
  rw [particleAction_congr hs,kernelConvolution_congr κ ha j]
  exact congrArg (_ - ·) (integral_congr_ae (hs.mul (ae_eq_refl _)))

theorem divergenceDifference_congr {a b : Cell d → ℝ}
    (ha : a =ᵐ[volume] b) (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) (κ : KernelDistribution d) :
    divergenceDifference (particleSlice ρ s) κ a = divergenceDifference (particleSlice ρ s) κ b := by
  simp only [divergenceDifference,kernelConvolution_congr (kernelDiv κ) ha]

theorem ParticleVersion.interaction_signed {p : ℝ × Cell d → ℝ} (h : ParticleVersion ρ q T)
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (κ : KernelDistribution d) :
    interactionSigned ρ κ r =ᵐ[volume.restrict (Icc 0 T)] signedRate q κ p := by
  filter_upwards [h.slice,hp.agree,SingularFlow.gradient_eq hp hC] with s hs hv hg
  unfold interactionSigned interactionVelocity interactionDivergence signedRate signedInteraction
  rw [hs,← velocityDifference_congr hv hg q s κ,← divergenceDifference_congr hv q s κ]
  rfl
end JabinWang
