import JabinWang.SkewVaryingCurrent

/-!
# Weak convergence of the separate terms of the particle equation
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

variable {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {κ : KernelDistribution d}
    {G : ℕ → Cell d → E} {U : Ultrafilter ℕ} {δ : ℝ}
    {q : ℕ → Population N d T} {B : ℕ → Potential d}
    {ρ : ℝ → Config N d → ℝ} {r : ℕ → ℝ → Config N d → ℝ}
    {w : Fin N → SpaceTime N d → E} {y : ℕ → Fin N → SpaceTime N d → E}

/-- All terms can be observed separately. In particular a cancellation
between large currents is not used to define either limiting current. -/
structure WeakLimit (U : Ultrafilter ℕ) (r : ℕ → ℝ → Config N d → ℝ)
    (ρ : ℝ → Config N d → ℝ) (y : ℕ → Fin N → SpaceTime N d → E)
    (w : Fin N → SpaceTime N d → E) (B : ℕ → Potential d) (A : Potential d)
    (G : ℕ → Cell d → E) (F : Cell d → E) (e : Fin d → E)
    (κ : KernelDistribution d) (σ T : ℝ) : Prop where
  density : ∀ b : SpaceTime N d → ℝ, MemLp b ⊤ (region N d T) →
    Tendsto (fun n => ∫ z, b z ∂particleLaw (base N d) (r n) T) U
      (𝓝 (∫ z, b z ∂particleLaw (base N d) ρ T))
  gradient : ∀ i j (b : SpaceTime N d → ℝ), MemLp b ⊤ (region N d T) →
    Tendsto (fun n => ∫ z, ⟪y n i z,e j⟫ * b z ∂region N d T) U
      (𝓝 (∫ z, ⟪w i z,e j⟫ * b z ∂region N d T))
  regular : ∀ φ, MovingConfiguration φ →
    Tendsto (fun n => ∫ z, regularParticleTest e (G n) σ φ z ∂particleLaw (base N d) (r n) T) U
      (𝓝 (∫ z, regularParticleTest e F σ φ z ∂particleLaw (base N d) ρ T))
  interaction : ∀ φ, MovingConfiguration φ →
    Tendsto (fun n => particleInteraction (particleLaw (base N d) (r n) T) κ e φ) U
      (𝓝 (particleInteraction (particleLaw (base N d) ρ T) κ e φ))
  skew : ∀ φ, MovingConfiguration φ →
    Tendsto (fun n => current (B n) (y n) e φ T) U (𝓝 (current A w e φ T))

theorem WeakLimit.congr {r' : ℕ → ℝ → Config N d → ℝ} {ρ' : ℝ → Config N d → ℝ}
    (h : WeakLimit U r ρ y w B A G F e κ σ T)
    (hr : ∀ n, particleLaw (base N d) (r n) T = particleLaw (base N d) (r' n) T)
    (hρ : particleLaw (base N d) ρ T = particleLaw (base N d) ρ' T) :
    WeakLimit U r' ρ' y w B A G F e κ σ T := by
  refine ⟨?_,h.gradient,?_,?_,h.skew⟩
  · simpa only [hr,hρ] using h.density
  · simpa only [hr,hρ] using h.regular
  simpa only [hr,hρ] using h.interaction

theorem WeakLimit.equation (h : WeakLimit U r ρ y w B A G F e κ σ T)
    (he : ∀ n, ParticleEquation (B n) (r n) (y n) e (G n) κ σ T)
    (hi : ∀ n, r n 0 =ᵐ[base N d] ρ 0)
    (hr : ∀ φ, MovingConfiguration φ →
      Integrable (regularParticleTest e F σ φ) (particleLaw (base N d) ρ T))
    (hw : ∀ φ, MovingConfiguration φ → ∀ i j, Integrable (entry A w e φ i j) (region N d T)) :
    ParticleEquation A ρ w e F κ σ T := by
  intro φ hφ ht
  refine ⟨hr φ hφ,hw φ hφ,?_⟩
  have hl := (((h.regular φ hφ).add (h.interaction φ hφ)).add (h.skew φ hφ)).add_const
    (∫ x, ρ 0 x * φ (0,x) ∂base N d)
  refine tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds
    (Eventually.of_forall fun n => ?_)
  have hh := (he n φ hφ ht).2.2
  have h₀ : (∫ x, r n 0 x * φ (0,x) ∂base N d) = ∫ x, ρ 0 x * φ (0,x) ∂base N d :=
    integral_congr_ae ((hi n).mono fun x hx => congrArg (· * φ (0,x)) hx)
  rw [h₀] at hh
  exact hh

end Skew

end

end JabinWang
