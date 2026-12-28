import JabinWang.ShearLowDimension
import JabinWang.ShearUniversal

/-!
# The critical dimension for solvability under the external divergence hypothesis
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

/-- Above the critical dimension arbitrarily small L¹ speed suffices
for failure, with the same number of particles, horizon, diffusivity
and interaction. Below it, no smallness is needed. -/
theorem dimension_iff (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    {ε : ℝ} (hε : 0 < ε) :
    ((∀ g : Cell m → ℝ, BoundedDivergence (field e g) 0 e →
      ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
        ∃ ρ w, Solution p ρ w e g κ θ σ T) ↔ m ≤ 2) ∧
    ((∀ g : Cell m → ℝ, BoundedDivergence (field e g) 0 e →
      eLpNorm (field e g) 1 (torusVolume (m+1)) < ENNReal.ofReal ε →
      ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
        ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g) κ σ T ∧
          ρ 0 =ᵐ[base N m] p) ↔ m ≤ 2) := by
  have pos (hm : m ≤ 2) (g : Cell m → ℝ) (hF : BoundedDivergence (field e g) 0 e)
      (p : State N m → ℝ) (hp : FiniteEntropyDensity (base N m) p) :=
    low_solution hm hN hT hθ hle e hk hd ha hF hp
  have neg (h : ∀ g : Cell m → ℝ, BoundedDivergence (field e g) 0 e →
      eLpNorm (field e g) 1 (torusVolume (m+1)) < ENNReal.ofReal ε →
      ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
        ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g) κ σ T ∧
          ρ 0 =ᵐ[base N m] p) : m ≤ 2 := by
    by_contra! hm
    have hm' : 0 < m := by omega
    have he : (2:ℝ) < m := by exact_mod_cast hm
    let a := ((m:ℝ) + 2) / 2
    have hl : 2 < a := by unfold a; linarith
    have hu : a < m := by unfold a; linarith
    obtain ⟨t,ht,hs⟩ := small hm' e.orthonormal one_pos (show a * 1 < m by rwa [mul_one]) hε
    rw [ENNReal.ofReal_one] at hs
    have hf := profile_divergence hm' hu e.orthonormal t
    exact hl.not_ge ((universal_iff hm hN hT hθ hle e hk hd ha hf
      (profile_controlled m t a) (profile_dominates m ht a) hu).2.mp (h _ hf hs))
  refine ⟨⟨fun h => neg fun g hf _ p hp => ?_, pos⟩, ⟨neg, fun hm g hf _ p hp => ?_⟩⟩
  · obtain ⟨ρ,w,hρ⟩ := h g hf p hp
    exact ⟨ρ,hρ.toProbabilityData,hρ.equation,hρ.initial_law⟩
  · obtain ⟨ρ,w,hρ⟩ := pos hm g hf p hp
    exact ⟨ρ,hρ.toProbabilityData,hρ.equation,hρ.initial_law⟩

end

end Shear

end JabinWang
