import JabinWang.ShearUniversalNonform
import JabinWang.ShearUniversalFamily
import JabinWang.ShearMixedPower

/-!
# Solvability beyond the quadratic form condition under bounded transverse motion
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}


variable {a b δ r L : ℝ}

/-- A single perturbation of arbitrarily small mass works for every
particle count, interaction, positive viscosity and finite-entropy datum. -/
theorem transverse_nonform (hm : 2 ≤ m) (ha : 0 < a)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (hH : BoundedDivergence H f e)
    (ht : TransverseField H e A) (hb : FormMultiplier (fun x => ‖H x‖)) :
    ∃ g : Cell m → ℝ, Speed g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x ∂torusVolume m) ≤ a ∧
      BoundedDivergence (field e g + H) f e ∧ ¬ FormMultiplier (fun x => ‖(field e g + H) x‖) ∧
      ∀ {N : ℕ} {T θ σ B : ℝ} {κ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ},
        0 < N → 0 < T → 0 < θ → θ ≤ σ → NegSobolev κ → NegSobolev (kernelDiv κ) →
        TransverseKernel κ K B → ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
          ∃ ρ w, Theorem1Solution p ρ w e (field e g + H) f κ θ σ T ∧
            ShiftedControl p ρ T (currentCoefficient N κ f σ T) := by
  obtain ⟨g,hg,hn,hi,hf,hc⟩ := (nonform_speed_iff ha).mpr hm
  have h := Perturbation.of_speed e.orthonormal hg hH ht hb
  refine ⟨g,hg,hn,hi,h.divergence,fun hx => hf ((h.form_iff e).mp hx),?_⟩
  intro N T θ σ B κ K hN hT hθ hle hk hd hK p hp
  exact transverse_existence hN hT hθ hle e hk hd hK h hp (hc.admissible hN hg hp)

end Shear

end

end JabinWang
