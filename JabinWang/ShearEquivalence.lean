import JabinWang.ShearGlobal

/-!
# A necessary and sufficient initial-data criterion for positive diffusivity
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {T σ θ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}
  {κ : KernelDistribution (m+1)}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}

/-- Only the transverse marginal at each label matters. The two
systems may have different particle counts and correlations. -/
theorem Admissible.transfer {M : ℕ} {p' : State M m → ℝ}
    (h : Admissible p g σ T) (he : ∀ i, ∃ j, site i p' = site j p) :
    Admissible p' g σ T := by
  intro i
  obtain ⟨j,hj⟩ := he i
  rw [hj]
  exact h j

theorem unit_of_equation (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g) κ σ T)
    (h₀ : ρ 0 =ᵐ[base N m] p) : Admissible p g 1 1 := by
  have hg := speed_of_divergence e hF
  have hi := admissible_of_equation hT hσ e ha hg.measurable hg.integrable hp h (ae_eq_refl _)
  exact ((admissible_iff hσ hT hp.initial.1 hp.initial.2 hg.integrable).mp hi).congr h₀

/-- At fixed initial law, a probability solution of the weak equation
exists precisely when one can realize Proposition 1 and Theorem 1
on the closed interval. The independent test uses only unit time and
unit diffusivity, even for compressible parallel interactions. -/
theorem criterion (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e) (hp : FiniteEntropyDensity (base N m) p) :
    ((∃ ρ w, Solution p ρ w e g κ θ σ T) ↔ Admissible p g 1 1) ∧
    ((∃ ρ, EntropySolution ρ e (field e g) 0 κ σ T ∧ ρ 0 =ᵐ[base N m] p) ↔
      Admissible p g 1 1) ∧
    ((∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g) κ σ T ∧
       ρ 0 =ᵐ[base N m] p) ↔ Admissible p g 1 1) := by
  have hw {ρ : ℝ → State N m → ℝ} := unit_of_equation (ρ := ρ) (p := p) hT (hθ.trans_le hle) e ha hF
  have hs := solution_of_admissible hN hT hθ hle e hk hd ha hF hp
  refine ⟨⟨fun ⟨ρ,_,h⟩ => hw h.toProbabilityData h.equation h.initial_law,hs⟩,
    ⟨fun ⟨ρ,⟨_,h⟩,h₀⟩ => hw h.toProbabilityData h.equation h₀,?_⟩,
    ⟨fun ⟨ρ,h,h',h₀⟩ => hw h h' h₀,?_⟩⟩
  · intro hi
    obtain ⟨ρ,w,h⟩ := hs hi
    exact ⟨ρ,⟨w,h.toCompactEntropySolution⟩,h.initial_law⟩
  intro hi
  obtain ⟨ρ,_,h⟩ := hs hi
  exact ⟨ρ,h.toProbabilityData,h.equation,h.initial_law⟩

end

end Shear

end JabinWang
