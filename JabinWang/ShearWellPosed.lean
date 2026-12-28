import JabinWang.ShearModel
import JabinWang.ShearNecessity
import JabinWang.UniformReference

/-!
# Existence, identification and Theorem 1 from the transverse moment
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

open PeriodicFlow

variable {e₀ : OrthonormalBasis (Fin (m+1)) ℝ E} {θ : ℝ}

/-- A solution realizing both the closed energy estimate and the
exact entropy identity. Every entropy solution with these initial
data has the same strong traces and the same gradient. -/
structure Realizes (p : State N m → ℝ) (ρ : ℝ → State N m → ℝ) (w : Fin N → Slab N m → E)
    (e : Fin (m+1) → E) (g : Cell m → ℝ) (κ : KernelDistribution (m+1))
    (θ σ T : ℝ) : Prop where
  solution : Proposition1Solution p ρ w e (field e g) 0 κ θ σ T
  equality : ExactSolution (Retained (Fin.succEmb m)) ρ ρ w e (field e g) 0 κ 0 0 σ T
  estimate : Theorem1 ρ (fun _ _ => 1) e (field e g) 0 κ T θ σ 1
  unique : ∀ (μ : ℝ → State N m → ℝ) v, CompactEntropySolution μ v e (field e g) 0 κ σ T →
    μ 0 =ᵐ[base N m] p → Identifies μ ρ v w T

theorem realizes (h : HeatFlow p ρ w e₀ θ σ T)
    (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (ha : Parallel κ)
    (hi : ParticleCurrent ρ (field e₀ g) T) :
    Realizes p ρ w e₀ g κ θ σ T := by
  have hv := transverse_drift e₀.orthonormal hF hk hd ha
  have hs := h.proposition hv hi
  have he := h.exact hv hi
  simp only [smooth_zero,div_zero,kernel_zero,zero_add] at hs he
  refine ⟨hs,he,UniformReference.estimate h.particles h.time h.viscosity h.lower e₀
    hk hd.div_mem hF ⟨w,hs.toCompactEntropySolution⟩,fun μ v hu h₀ => ?_⟩
  exact h.identifies hv (by simpa only [smooth_zero,div_zero,kernel_zero,zero_add] using hu) h₀

theorem realizes_of_occupation (h : HeatFlow p ρ w e₀ θ σ T)
    (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (ha : Parallel κ)
    (hg : Measurable g) (hu : Controlled g a) (hi : Occupation ρ T a) :
    Realizes p ρ w e₀ g κ θ σ T := by
  haveI := particleLaw_finite (ν := torusVolume (m+1))
    h.solution.measurable h.solution.nonneg h.solution.mass
  exact realizes h hF hk hd ha (hi.current e₀.orthonormal hg hu)

theorem realizes_of_moment (h : HeatFlow p ρ w e₀ θ σ T)
    (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (ha : Parallel κ)
    (hg : Measurable g) (hu : Controlled g a) (h₂ : 2 < a) (hm : a < m)
    (hi : InitialMoment p (a - 2)) : Realizes p ρ w e₀ g κ θ σ T :=
  realizes_of_occupation h hF hk hd ha hg hu (heat_occupation h h₂ hm hi)

/-- All intermediate notions from a probability solution of (6) to an
exact solution of (6) and (8) are equivalent for these data. -/
theorem moment_iff (h : HeatFlow p ρ w e₀ θ σ T)
    (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (ha : Parallel κ)
    (hg : Measurable g) (hu : Controlled g a) (hl : Dominates g a) (h₂ : 2 < a) (hm : a < m) :
    (Realizes p ρ w e₀ g κ θ σ T ↔ InitialMoment p (a - 2)) ∧
    ((∃ μ : ℝ → State N m → ℝ, μ 0 =ᵐ[base N m] p ∧ ProbabilityData μ T ∧
        CompactParticleEquation μ e₀ (field e₀ g) κ σ T) ↔ InitialMoment p (a - 2)) ∧
    (NoFlow e₀ (field e₀ g) κ p ↔ ¬ InitialMoment p (a - 2)) := by
  have hr := realizes_of_moment h hF hk hd ha hg hu h₂ hm
  have hn := fun h' : Realizes p ρ w e₀ g κ θ σ T =>
    h'.solution.toCompactEntropySolution
  have hi := fun (μ : ℝ → State N m → ℝ) (hi : μ 0 =ᵐ[base N m] p)
    (hp : ProbabilityData μ T) (he : CompactParticleEquation μ e₀ (field e₀ g) κ σ T) =>
      (moment_of_equation h₂ hm.le h.time e₀ ha hg hl hp he).congr hi
  exact ⟨⟨fun hs => hi ρ hs.solution.initial_law (hn hs).toProbabilityData (hn hs).equation,hr⟩,
    ⟨fun ⟨μ,hp,hq,he⟩ => hi μ hp hq he,
      fun hp => ⟨ρ,(hr hp).solution.initial_law,(hn (hr hp)).toProbabilityData,(hn (hr hp)).equation⟩⟩,
    ⟨fun hf hp => hf T h.time σ ρ (hr hp).solution.initial_law
      (hn (hr hp)).toProbabilityData (hn (hr hp)).equation,
      no_flow_of_moment h₂ hm.le e₀ ha hg hl⟩⟩

end

end Shear

end JabinWang
