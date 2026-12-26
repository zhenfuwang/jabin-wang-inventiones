import JabinWang.Theorem1AE
import JabinWang.WeakTimeBalance

/-!
# Entropy solutions in the integrated formulation of Definition 2

The particle equation uses the Laplacian of a smooth test. The weak
gradient identity identifies the score, while (8) is a separate
almost-everywhere inequality. Each test can have its own exceptional
set. A single full-measure set suffices for a sequence of approximants.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped RealInnerProductSpace

variable {X E : Type*} {N d : ℕ}

/-- Restrict a test class to a sequence without changing its Hessians. -/
def LiouvilleTests.along (T : LiouvilleTests X E N d) (S : ℕ → TestData (Fin N → X) E N) :
    LiouvilleTests X E N d :=
  ⟨fun φ => ∃ n, φ = S n, T.hessian⟩

variable [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation (8) with its actual time quantifier. The pairing `δ` of
the empirical divergence with the density includes the factor `1 / N`. -/
def EntropyDissipation (ν : Measure X) (ρ : ℝ → (Fin N → X) → ℝ)
    (u : Fin N → ℝ × (Fin N → X) → E) (σN t : ℝ) (divF : ℝ → X → ℝ) (δ : ℝ → ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => ν)
  ∀ᵐ s ∂volume.restrict (Icc 0 t),
    logPairing m (ρ s) (ρ s) + σN * scoreEnergy (particleLaw m ρ s) u ≤
      logPairing m (ρ 0) (ρ 0) - (∫ z, liftSum N divF z ∂particleLaw m ρ s) - δ s

/-- Definition 2 on a specified class of spatially smooth tests. The
particle equation is tested against smooth time functions vanishing
at the final time. The initial value enters through the boundary term.
The drift and the divergence are distributional actions. Finiteness
assumptions ensure that the real integrals in (8) have their usual values. -/
structure EntropySolutionOnTests (ν : Measure X) (ρ : ℝ → (Fin N → X) → ℝ)
    (u : Fin N → ℝ × (Fin N → X) → E) (σN t : ℝ) (T : LiouvilleTests X E N d)
    (drift : ℝ → TestData (Fin N → X) E N → ℝ) (divF : ℝ → X → ℝ) (δ : ℝ → ℝ) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  nonneg : ∀ s x, 0 ≤ ρ s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂(Measure.pi fun _ => ν)) = 1
  initial : Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) (Measure.pi fun _ => ν)
  entropy : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => ν)
  particle : ∀ᵐ s ∂volume.restrict (Icc 0 t),
    ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  weak : ∀ φ, T.admissible φ →
    let m := Measure.pi (fun _ : Fin N => ν)
    WeakTimeBalance (fun s => weakPairing m (ρ s) (φ.value s))
      (fun s => let μ := particleLaw m ρ s
                (∫ z, φ.dt z ∂μ) + drift s φ + σN * testTrace μ (T.hessian φ)) t
  gradient : ∀ φ, T.admissible φ → ∀ᵐ s ∂volume.restrict (Icc 0 t),
    let μ := particleLaw (Measure.pi fun _ => ν) ρ s
    testTrace μ (T.hessian φ) = -scoreCross μ u φ.grad
  dissipation : EntropyDissipation ν ρ u σN t divF δ

variable {ν : Measure X} {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ}
  {u : Fin N → ℝ × (Fin N → X) → E} {e : Fin d → E} {P : ℝ → InteractionFields X d}
  {R : ReferenceEquation X E} {T : LiouvilleTests X E N d} {σ σN s t : ℝ}
  {δ : ℝ → ℝ} {divF : ℝ → X → ℝ} {drift : ℝ → TestData (Fin N → X) E N → ℝ}

/-- Intersect only countably many full-measure sets. The weak gradient
moves one derivative in the diffusion term onto the density. -/
theorem EntropySolutionOnTests.along
    (h : EntropySolutionOnTests ν ρ u σN t T drift divF δ)
    (ht : 0 ≤ t) {S : ℕ → TestData (Fin N → X) E N} (hS : ∀ n, T.admissible (S n)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      WeakTesting (Measure.pi fun _ => ν) ρ u σN s (T.along S).admissible (drift s) ∧
      WeakGradientTesting (particleLaw (Measure.pi fun _ => ν) ρ s) u (T.along S) := by
  have hw := ae_all_iff.mpr fun n => (h.weak _ (hS n)).endpoints ht
  have hg := ae_all_iff.mpr fun n => h.gradient _ (hS n)
  filter_upwards [hw, hg] with s hws hgs
  constructor
  · rintro φ ⟨n, rfl⟩
    have heq := hws n
    dsimp only at heq
    rw [hgs n, mul_neg, ← sub_eq_add_neg] at heq
    exact heq
  · rintro φ ⟨n, rfl⟩
    exact hgs n

/-- Conditions on the kernel representatives and the reference equation.
These are separate from the particle entropy solution. -/
structure ReferenceAndKernel (ν : Measure X) (ρ : ℝ → (Fin N → X) → ℝ) (r : ℝ → X → ℝ)
    (u : Fin N → ℝ × (Fin N → X) → E) (e : Fin d → E) (P : ℝ → InteractionFields X d)
    (R : ReferenceEquation X E) (σ s δ : ℝ) : Prop where
  empirical : ∀ i, MemLp (empiricalPotential e P i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  mean : ∀ i, MemLp (meanPotential ν r P e i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  drift : ∀ i, MemLp (R.lift i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  matrix : ∀ i k, AEStronglyMeasurable (matrixFluctuation ν r P i k)
    (particleLaw (Measure.pi fun _ => ν) ρ s)
  external : Integrable (liftSum N R.divF) (particleLaw (Measure.pi fun _ => ν) ρ s)
  convolution : Integrable (liftSum N R.divMean) (particleLaw (Measure.pi fun _ => ν) ρ s)
  trace : ∀ᵐ z ∂particleLaw (Measure.pi fun _ => ν) ρ s, ∀ i : Fin N,
    R.lap z.1 (z.2 i) = ∑ k : Fin d, (P z.1).hess (finProdFinEquiv (k, k)) (z.2 i)
  reference : ∀ᵐ z ∂particleLaw (Measure.pi fun _ => ν) ρ s, ∀ i : Fin N,
    R.dt z.1 (z.2 i) + r z.1 (z.2 i) * ⟪R.drift z.1 (z.2 i), referenceScore e r P i z⟫ +
      r z.1 (z.2 i) * (R.divF z.1 (z.2 i) + R.divMean z.1 (z.2 i)) = σ * R.lap z.1 (z.2 i)
  empirical_div : DensityDivergencePairing (Measure.pi fun _ => ν) ρ s u (empiricalPotential e P) δ
  mean_div : DensityDivergencePairing (Measure.pi fun _ => ν) ρ s u (meanPotential ν r P e)
    (∫ z, liftSum N R.divMean z ∂particleLaw (Measure.pi fun _ => ν) ρ s)

/-- The distributional drift in the entropy solution, indexed by the
upper endpoint of the time integral. -/
noncomputable def particleDrift (ν : Measure X) (ρ : ℝ → (Fin N → X) → ℝ) (r : ℝ → X → ℝ)
    (P : ℝ → InteractionFields X d) (e : Fin d → E) (u : Fin N → ℝ × (Fin N → X) → E)
    (R : ReferenceEquation X E) (T : LiouvilleTests X E N d) (s : ℝ) :
    TestData (Fin N → X) E N → ℝ :=
  liouvilleDrift (particleLaw (Measure.pi fun _ => ν) ρ s) ν r P e u R T

/-- Assemble the data on good times using one fixed approximating
sequence. No uniform exceptional set over all smooth tests is required. -/
theorem EntropySolutionOnTests.weakSteps
    (h : EntropySolutionOnTests ν ρ u σN t T (particleDrift ν ρ r P e u R T) R.divF δ)
    (ht : 0 ≤ t) {S : ℕ → TestData (Fin N → X) E N} (hS : ∀ n, T.admissible (S n))
    (hclosure : ∀ s ∈ Icc 0 t, LogTestClosure ν ρ r P e R (T.along S) s)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t), ReferenceAndKernel ν ρ r u e P R σ s (δ s)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      WeakLiouvilleStep ν ρ r u e P R (T.along S) σ σN s (δ s) := by
  filter_upwards [h.entropy, h.particle, h.along ht hS, h.dissipation, hdata,
    ae_restrict_mem measurableSet_Icc] with s hent hu hw hd hk hs
  exact ⟨hent, hu, hk.empirical, hk.mean, hk.drift, hk.matrix, hk.external, hk.convolution,
    hk.trace, hk.reference, hw.1, hclosure s hs, hk.empirical_div, hk.mean_div, hw.2, hd⟩

end JabinWang
