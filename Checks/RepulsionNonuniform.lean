import Checks.RepulsionObserved
import JabinWang.PeriodicSingleWellPosed
import JabinWang.PeriodicProjectedInitial

/-!
# Nonuniform and correlated data for the singular repulsive system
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

theorem Transverse.drift {e : Fin d → E} (h : Transverse j e F τ) :
    TransverseDrift (singleAxis j) e F τ :=
  ⟨h.field,fun _ => h.field_zero,h.kernel_mem,h.solenoidal,fun _ => h.kernel_zero⟩

/-- Any finite-entropy density on the active coordinates is allowed.
The common solution is chosen before the divergence-free perturbations.
There is no independent assumption on the induced external current. -/
theorem nonuniform (j : Fin d) (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    {u : (Fin N → Cell 1) → ℝ} (hu : Measurable u)
    (hp : ∀ᵐ y ∂base N 1, 0 ≤ u y) (hm : (∫ y, u y ∂base N 1) = 1)
    (hi : absoluteKL (base N 1) u ≠ ⊤) :
    let p := fun x => u (project (singleAxis j) x)
    ∃ ρ w, (∀ t ∈ Icc 0 T, UniformComplement (singleAxis j) (ρ t)) ∧
      (∀ f : Cell d → ℝ, Integrable f (torusVolume d) → ∀ i : Fin N,
        Integrable (fun z => f (z.2 i)) (particleLaw (base N d) ρ T)) ∧
      ∀ F τ, Transverse j e F τ →
        Proposition1Solution p ρ w e F 0 (interaction j + τ) σ σ T ∧
        Theorem1 ρ (fun _ _ => 1) e F 0 (interaction j + τ) T σ σ 1 ∧
        ExactSolution (Retained (singleAxis j)) ρ ρ w e F 0 (interaction j + τ)
          0 (gibbsKernel (repulsiveCosine j)) σ T ∧
        ∀ μ v, CompactEntropySolution μ v e F 0 (interaction j + τ) σ T →
          μ 0 =ᵐ[base N d] p → Identifies μ ρ v w T := by
  intro p
  have hv : UniformComplement (singleAxis j) p :=
    uniformComplement_of_lift _ hp hm (ae_eq_refl _)
  have hk : absoluteKL (base N d) p ≠ ⊤ := (projection_kl _ hu hp hm).trans_ne hi
  obtain ⟨ρ,w,_,hs,ht,hb⟩ := single_well_posed hN hT hσ le_rfl e (coefficients j) hk hv
  have hzero : smoothField e 0 = 0 := by ext; simp [smoothField]
  have hdiv : classicalDivergence (0 : Fin d → Cell d → ℝ) = 0 := by
    funext x
    simp [classicalDivergence,cellPartial]
  refine ⟨ρ,w,hs,ht,fun F τ ha => ?_⟩
  obtain ⟨_,hr,hx,hy⟩ := hb F τ ha.drift
  rw [hzero,zero_add,hdiv] at hr hx hy
  exact ⟨hr,theorem1_compact hN hT hσ le_rfl zero_lt_one e (ha.mem e).1 (ha.mem e).2
    ha.field (uniform_reference d T) (ha.reference e hT σ) ⟨w,hr.toCompactEntropySolution⟩,
    hx,hy⟩

end Checks.Repulsion

end JabinWang
