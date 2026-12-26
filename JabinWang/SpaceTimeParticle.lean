import JabinWang.KernelEquations

/-!
# Space-time testing of the particle equation

Equation (6) is tested against a smooth periodic function of time and all
particle positions, with a scalar time cutoff. The initial pairing is
included explicitly. A time-independent spatial test recovers the joint
Liouville identity. On each time slice the drift uses only the spatial
test gradients there, even for a distributional kernel.
-/

namespace JabinWang
open MeasureTheory Finset Filter
open scoped ContDiff RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak particle equation with time-dependent configuration tests. -/
def SpaceTimeParticleEquation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (e : Fin d → E) (F : Cell d → E) (κ : KernelDistribution d) (σN t : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  ∀ φ : ℝ × (Fin N → Cell d) → ℝ, ContDiff ℝ ∞ φ →
    (∀ q (a : Fin N → Fin d → ℤ),
      Function.Periodic (fun x => φ (q, x)) (fun i j => (a i j : ℝ))) →
    let p := fun s => ∫ x, ρ s x * φ (s, x) ∂m
    let b := fun s => kernelConfiguration ρ e F κ (fun x => φ (s, x)) s
    let g := fun s => (∫ x, ρ s x * deriv (fun q => φ (q, x)) s ∂m) + b s +
      σN * (∫ x, ρ s x * jointLaplacian (fun y => φ (s, y)) x ∂m)
    IntervalIntegrable b volume 0 t ∧
      ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η t = 0 →
        (∫ s in (0 : ℝ)..t, (p s - p 0) * deriv η s) = -(∫ s in (0 : ℝ)..t, g s * η s)

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {κ : KernelDistribution d} {σN t : ℝ}

/-- Time-independent tests give the joint spatial weak formulation. -/
theorem SpaceTimeParticleEquation.joint (h : SpaceTimeParticleEquation ρ e F κ σN t) :
    JointLiouvilleEquation ρ (kernelConfiguration ρ e F κ) σN t := by
  intro φ hφ
  obtain ⟨hi, heq⟩ := h (fun z => φ z.2) (hφ.1.comp contDiff_snd) (fun _ => hφ.2.1)
  refine ⟨hi, fun η hη ht => ?_⟩
  simpa only [deriv_const, mul_zero, integral_zero, zero_add] using heq η hη ht

/-- Changing a scalar weight on a null set leaves every regularized
pair integral, and hence the particle action, unchanged. -/
theorem particleAction_congr {ι : Type*} {μ : Measure (ℝ × (Fin N → Cell d))}
    {A : CellAction d ι} {a : ι} {i : Fin N} {b c : ℝ × (Fin N → Cell d) → ℝ}
    (h : b =ᵐ[μ] c) : particleAction μ A a i b = particleAction μ A a i c := by
  refine congrArg (limUnder atTop) (funext fun n => ?_)
  unfold pairRow
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun l _ => integral_congr_ae ?_)
  filter_upwards [h] with z hz
  rw [hz]

/-- On the time slice at `s`, any two tests having the same configuration
gradient at that time have the same drift action. -/
theorem kernelParticleDrift_congr (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ)
    {T S : TestData (Fin N → Cell d) E N}
    (h : ∀ x i, T.grad i (s, x) = S.grad i (s, x)) :
    kernelParticleDrift (particleSlice ρ s) F κ e T =
      kernelParticleDrift (particleSlice ρ s) F κ e S := by
  refine sum_congr rfl fun i _ => ?_
  have hi : T.grad i =ᵐ[particleSlice ρ s] S.grad i := by
    filter_upwards [particleSlice_time ρ s] with z hz
    simpa only [← hz] using h z.2 i
  refine congrArg₂ (· + ·) (integral_congr_ae ?_) (sum_congr rfl fun j _ =>
    particleAction_congr ?_)
  · filter_upwards [hi] with z hz
    rw [hz]
  · filter_upwards [hi] with z hz
    rw [hz]

end JabinWang
