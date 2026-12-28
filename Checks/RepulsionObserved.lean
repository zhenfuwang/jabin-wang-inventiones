import Checks.RepulsionSimultaneous
import JabinWang.PeriodicCoordinateCoefficients
import JabinWang.PeriodicIdentification

/-!
# Recovering entropy from the active coordinate of the repulsive mode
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

theorem coefficients (j : Fin d) :
    CoordinateCoefficients (singleAxis j) 0 (gibbsKernel (repulsiveCosine j)) := by
  have hv : DependsOn (singleAxis j) (repulsiveCosine j) := by
    intro x y he
    have ha : x j = y j := he 0
    simp [repulsiveCosine,cosinePotential,ha]
  exact ⟨fun _ => ⟨contDiff_const,fun _ _ => rfl⟩,(repulsive_pair j).kernel_test,
    fun _ _ _ _ => rfl,fun l x y he => congrArg ((2:ℝ) * ·) (hv.partial l x y he),
    (repulsive_pair j).kernel_mean⟩

theorem Transverse.model {e : Fin d → E} (h : Transverse j e F τ) :
    ObservedModel (N := N) (Retained (singleAxis j)) e F 0 (interaction j + τ)
      0 (gibbsKernel (repulsiveCosine j)) := by
  refine ((DriftModel.pairs (repulsive_pair j).kernel_test).add h.solenoidal).coordinates
    (coefficients j).external_dep (coefficients j).interaction_dep (fun _ => ⟨h.field_zero,?_⟩)
  intro ψ hp
  change (interaction j + τ) j ψ = _
  simp [interaction,functionKernel,h.kernel_zero ψ hp,singleAxis]

variable (e : OrthonormalBasis (Fin d) ℝ E)

/-- Exact production for every positive particle number, including
the system with one particle and no off-diagonal force. -/
theorem Transverse.exact (h : Transverse j e F τ) (hT : 0 < T) (hσ : 0 < σ)
    (hp : Proposition1Solution (fun _ => 1) μ v e F 0 (interaction j + τ) σ σ T) :
    ExactSolution (Retained (singleAxis j)) μ μ v e F 0 (interaction j + τ)
      0 (gibbsKernel (repulsiveCosine j)) σ T :=
  exact_of_proposition e hT.le hσ.le h.model hp (by simp [absoluteKL,densityKL])
    (determines_uniform (fun _ _ _ => rfl) (ae_eq_refl _))

theorem Transverse.identifies (h : Transverse j e F τ) (hN : 0 < N)
    (hT : 0 < T) (hσ : 0 < σ)
    (hp : Proposition1Solution (fun _ => 1) μ v e F 0 (interaction j + τ) σ σ T)
    (hρ : CompactEntropySolution ρ w e F 0 (interaction j + τ) σ T)
    (hi : ρ 0 =ᵐ[base N d] fun _ => 1) : Identifies ρ μ w v T :=
  (h.exact e hT hσ hp).identifies e hN hT hσ (h.mem e).1 (h.mem e).2 h.field h.model hρ
    (hi.trans hp.initial_law.symm)

end Checks.Repulsion

end JabinWang
