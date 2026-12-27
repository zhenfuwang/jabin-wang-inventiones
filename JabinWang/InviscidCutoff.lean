import JabinWang.InviscidObservable

/-!
# Recovering time derivatives from compact tests

The initial contribution in the particle equation gives the initial
observation in the weak time derivative. The generator itself needs
to be integrable only on strict prefixes of the time interval.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {K : Fin d → Cell d → ℝ} {τ s t : ℝ} {φ : ℝ × (Fin N → Cell d) → ℝ}

namespace JointEquation

theorem source (h : JointEquation ρ e F K τ t) (hφ : MovingConfiguration φ)
    (hv : InvariantTest φ) :
    CutoffSource ρ φ (jointGenerator e F K τ φ) t := by
  intro η hη
  obtain ⟨hi, hj, heq⟩ := h _ (hφ.mul_time hη.smooth) (hv.mul_time η) (hη.product φ)
  rw [← funext (generator_cutoff hφ hη.smooth e F K τ)]
  exact ⟨hi.add hj, heq⟩

theorem integrable_prefix (h : JointEquation ρ e F K τ t) (hφ : MovingConfiguration φ)
    (hv : InvariantTest φ) (hs : s ∈ Ioo 0 t) :
    Integrable (jointGenerator e F K τ φ) (particleLaw (jointVolume N d) ρ s) :=
  (h.source hφ hv).integrable_prefix hs

theorem balance (h : JointEquation ρ e F K τ t) (hp : ProbabilityData ρ t)
    (ht : 0 ≤ t) (hφ : MovingConfiguration φ) (hv : InvariantTest φ) :
    InteriorBalance (fun s => ∫ x, ρ s x * φ (s, x) ∂jointVolume N d)
      (fun s => ∫ x, ρ s x * jointGenerator e F K τ φ (s, x) ∂jointVolume N d) t :=
  (h.source hφ hv).balance hp ht hφ

end JointEquation
end JabinWang.Inviscid
