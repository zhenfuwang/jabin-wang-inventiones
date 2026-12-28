import JabinWang.ShearCritical
import JabinWang.ShearNonexistence

/-!
# The sharp exponent for solvability from all finite-entropy laws
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {θ : ℝ} {c : Cell m}

/-- At any fixed particle count, diffusion and positive time, universal
solvability for a comparable power is equivalent to a ≤ 2. Necessity
uses only the existence of probability solutions to (6). -/
theorem universal_iff (hm : 2 < m) (hN : 0 < N) (hT : 0 < T)
    (hθ : 0 < θ) (hle : θ ≤ σ) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e)
    (hu : Controlled g a) (hl : Dominates g a) (hb : a < m) :
    ((∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
      ∃ ρ w, Solution p ρ w e g κ θ σ T) ↔ a ≤ 2) ∧
    ((∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
      ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g) κ σ T ∧
        ρ 0 =ᵐ[base N m] p) ↔ a ≤ 2) := by
  have pos (h : a ≤ 2) (p : State N m → ℝ) (hp : FiniteEntropyDensity (base N m) p) :=
    critical_solution hm hN hT hθ hle e hk hd ha hF hp hu h
  have forget (p : State N m → ℝ) (h : ∃ ρ w, Solution p ρ w e g κ θ σ T) :
      ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g) κ σ T ∧
        ρ 0 =ᵐ[base N m] p := by
    obtain ⟨ρ,w,h⟩ := h
    exact ⟨ρ,h.toProbabilityData,h.equation,h.initial_law⟩
  have neg (h : ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
      ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g) κ σ T ∧
        ρ 0 =ᵐ[base N m] p) : a ≤ 2 := by
    by_contra! h'
    let b : ℝ := m + 2 - a
    have hb₀ : 0 ≤ b := by unfold b; linarith
    have hb' : b < m := by unfold b; linarith
    have hm' : 0 < m := by omega
    obtain ⟨ρ,hρ,heq,hi⟩ := h _ (initial_finite hN hm' hb₀ hb').1
    have hn := no_flow hN hm' (by linarith : 0 ≤ a) hb₀ hb' (by unfold b; linarith)
      e ha (speed_of_divergence e hF).measurable hl
    exact hn T hT σ ρ hi hρ heq
  exact ⟨⟨fun h => neg (fun p hp => forget p (h p hp)), pos⟩,
    ⟨neg, fun h p hp => forget p (pos h p hp)⟩⟩

end

end Shear

end JabinWang
