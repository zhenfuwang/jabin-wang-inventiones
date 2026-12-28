import JabinWang.ShearWeakSpeed
import JabinWang.ShearUniversal

/-!
# The optimal Lebesgue exponent for universal shear solvability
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

/-- At any fixed N and fixed parallel interaction, the weak critical
space gives all solutions. Below the threshold, even arbitrarily small
strong norms do not suffice for probability solutions. -/
theorem weak_iff (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) :
    ((∀ g : Cell m → ℝ, BoundedDivergence (field e g) 0 e →
      (∃ B, WeakTail (torusVolume m) q g B) →
      ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
        ∃ ρ w, Solution p ρ w e g κ θ σ T) ↔ (m:ℝ)/2 ≤ q) ∧
    ((∀ g : Cell m → ℝ, BoundedDivergence (field e g) 0 e →
      eLpNorm (field e g) (ENNReal.ofReal q) (torusVolume (m+1)) < ENNReal.ofReal ε →
      ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
        ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g) κ σ T ∧
          ρ 0 =ᵐ[base N m] p) ↔ (m:ℝ)/2 ≤ q) := by
  have pos (h : (m:ℝ)/2 ≤ q) (g : Cell m → ℝ) (hF : BoundedDivergence (field e g) 0 e)
      (hb : ∃ B, WeakTail (torusVolume m) q g B) (p : State N m → ℝ)
      (hp : FiniteEntropyDensity (base N m) p) :
      ∃ ρ w, Solution p ρ w e g κ θ σ T := by
    obtain ⟨B,hB⟩ := hb
    exact weak_solution h hN hT hθ hle e hk hd ha hF hp hB
  have neg (h : ∀ g : Cell m → ℝ, BoundedDivergence (field e g) 0 e →
      eLpNorm (field e g) (ENNReal.ofReal q) (torusVolume (m+1)) < ENNReal.ofReal ε →
      ∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
        ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g) κ σ T ∧
          ρ 0 =ᵐ[base N m] p) : (m:ℝ)/2 ≤ q := by
    by_contra! hlt
    have hm : 2 < m := by exact_mod_cast (show (2:ℝ) < m by linarith)
    have hm' : 0 < m := by omega
    have hq' := zero_lt_one.trans_le hq
    obtain ⟨a,_,hl,hu,haq,_⟩ := exponents hm hq' (by linarith)
    obtain ⟨t,ht,hs⟩ := small hm' e.orthonormal hq' haq hε
    have hf := profile_divergence hm' hu e.orthonormal t
    exact hl.not_ge ((universal_iff hm hN hT hθ hle e hk hd ha hf
      (profile_controlled m t a) (profile_dominates m ht a) hu).2.mp (h _ hf hs))
  refine ⟨⟨fun h => neg fun g hf hs p hp => ?_,pos⟩,⟨neg,fun h g hf hs p hp => ?_⟩⟩
  · obtain ⟨ρ,w,hρ⟩ := h g hf (weak_of_small_norm e hf hq hs) p hp
    exact ⟨ρ,hρ.toProbabilityData,hρ.equation,hρ.initial_law⟩
  · obtain ⟨ρ,w,hρ⟩ := pos h g hf (weak_of_small_norm e hf hq hs) p hp
    exact ⟨ρ,hρ.toProbabilityData,hρ.equation,hρ.initial_law⟩

end

end Shear

end JabinWang
