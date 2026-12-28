import Checks.RepulsionSharpTrace

/-!
# One sharp law for every solution and every transverse perturbation
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}


open PeriodicFlow

variable {j : Fin d} {F : Cell d → E} {τ : KernelDistribution d}
  {μ ν : ℝ → (Fin N → Cell d) → ℝ} {v : Fin N → ℝ × (Fin N → Cell d) → E}

variable (e : OrthonormalBasis (Fin d) ℝ E)

/-- Starting from the independent uniform law, each transverse system
has one and the same evolution. All time traces use the sharp estimates.
The gradient of every original solution is identified as well. -/
theorem simultaneous_unique (j : Fin d) (hT : 0 < T) (hσ : 0 < σ) :
    ∃ (P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
      (W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E),
      ∀ N, 0 < N →
        SharpEvolution (P N) σ T ∧
        Proposition1Solution (fun _ => 1) (P N) (W N) e 0 0 (interaction j) σ σ T ∧
        ∀ F τ, Transverse j e F τ →
          Proposition1Solution (fun _ => 1) (P N) (W N) e F 0 (interaction j + τ) σ σ T ∧
          Theorem1 (P N) (fun _ _ => 1) e F 0 (interaction j + τ) T σ σ 1 ∧
          ExactSolution (Retained (singleAxis j)) (P N) (P N) (W N) e F 0
            (interaction j + τ) 0 (gibbsKernel (repulsiveCosine j)) σ T ∧
          ∀ ρ w, CompactEntropySolution ρ w e F 0 (interaction j + τ) σ T →
            ρ 0 =ᵐ[base N d] (fun _ => 1) →
            Identifies ρ (P N) w (W N) T ∧ SharpTraces ρ σ T := by
  obtain ⟨P,W,h⟩ := simultaneous j hT hσ e
  refine ⟨P,W,fun N hn => ?_⟩
  obtain ⟨ha,hp,hv⟩ := h N hn
  refine ⟨ha,hp,fun F τ hz => ?_⟩
  obtain ⟨hq,ht⟩ := hv F τ hz
  refine ⟨hq,ht,hz.exact e hT hσ hq,fun _ _ hρ hi => ?_⟩
  have hu := hz.identifies e hn hT hσ hq hρ hi
  exact ⟨hu,ha.traces hT hu⟩

/-- The observed trajectories are sharp without a prescribed construction
of the weak solution or an exchangeability hypothesis. -/
theorem Transverse.all_solutions (h : Transverse j e F τ) (hN : 0 < N)
    (hT : 0 < T) (hσ : 0 < σ) (hρ : EntropySolution ρ e F 0 (interaction j + τ) σ T)
    (hi : ρ 0 =ᵐ[base N d] fun _ => 1) :
    SharpTraces ρ σ T ∧ ∃ μ v, JointLimit ρ μ T ∧ SharpEvolution μ σ T ∧
      Proposition1Solution (fun _ => 1) μ v e F 0 (interaction j + τ) σ σ T ∧
      ∀ s ∈ Icc 0 T, entropyDefect μ v 0 (interaction j + τ) σ s = 0 ∧
        StrongTraceAt ρ μ T s (μ s) := by
  obtain ⟨P,W,hp⟩ := simultaneous_unique e j hT hσ
  obtain ⟨ha,_,hv⟩ := hp N hN
  obtain ⟨hs,_,he,hu⟩ := hv F τ h
  obtain ⟨w,hw⟩ := hρ
  obtain ⟨hl,hr⟩ := hu ρ w hw hi
  exact ⟨hr,P N,W N,hl.limit,ha,hs,fun _ ht => ⟨he.equality _ ht,hl.strong _ ht⟩⟩

end Checks.Repulsion

end JabinWang
