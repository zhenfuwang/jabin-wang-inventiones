import JabinWang.ShearGeneralMoment

/-!
# Exact power criteria for a parallel kernel of arbitrary divergence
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

variable {a t : ℝ}

theorem power_criterion (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e) (hp : FiniteEntropyDensity (base N m) p)
    (hu : Controlled g a) (hl : Dominates g a) (h₂ : 2 < a) (hm : a < m) :
    ((∃ ρ w, Solution p ρ w e g κ θ σ T) ↔ InitialMoment p (a-2)) ∧
    ((∃ ρ, EntropySolution ρ e (field e g) 0 κ σ T ∧ ρ 0 =ᵐ[base N m] p) ↔
      InitialMoment p (a-2)) ∧
    ((∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e (field e g) κ σ T ∧
       ρ 0 =ᵐ[base N m] p) ↔ InitialMoment p (a-2)) ∧
    (NoFlow e (field e g) κ p ↔ ¬ InitialMoment p (a-2)) := by
  have hg := speed_of_divergence e hF
  have hi := admissible_moment_iff hN hp hg hu hl h₂ hm
  obtain ⟨h₁,h₂',h₃⟩ := criterion hN hT hθ hle e hk hd ha hF hp
  refine ⟨h₁.trans hi,h₂'.trans hi,h₃.trans hi,⟨?_,
    no_flow_of_moment h₂ hm.le e ha hg.measurable hl⟩⟩
  intro h hf
  obtain ⟨ρ,hp',heq,h₀⟩ := (h₃.trans hi).mpr hf
  exact h T hT σ ρ h₀ hp' heq

theorem profile_moment_iff (hN : 0 < N) (hp : FiniteEntropyDensity (base N m) p)
    (ht : 0 < t) (ha : 2 < a) (hm : a < m) :
    Admissible p (profile t a) 1 1 ↔ InitialMoment p (a - 2) := by
  have h₀ : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have hg : Speed (profile (m := m) t a) :=
    ⟨profile_measurable m t a,fun z y => congrArg (t * ·) (power_periodic a z y),
      (power_integrable h₀ hm).const_mul t⟩
  exact admissible_moment_iff hN hp hg (profile_controlled m t a)
    (profile_dominates m ht a) ha hm

end

end Shear

end JabinWang
