import Checks.RepulsionSymmetry

/-!
# One family for all transverse solenoidal perturbations
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

/-- The added kernel and field are divergence free, with vanishing
component in the active direction of the repulsive mode. -/
structure Transverse (j : Fin d) (e : Fin d → E) (F : Cell d → E)
    (τ : KernelDistribution d) : Prop where
  kernel_mem : NegSobolev τ
  solenoidal : DivergenceFreeKernel τ
  kernel_zero : ∀ ψ, PeriodicTest ψ → τ j ψ = 0
  field : BoundedDivergence F 0 e
  field_zero : fieldComponent F e j =ᵐ[torusVolume d] 0

variable {j : Fin d} {F : Cell d → E} {τ : KernelDistribution d}
  (e : OrthonormalBasis (Fin d) ℝ E) (h : Transverse j e F τ)

include h

theorem Transverse.mem :
    NegSobolev (interaction j + τ) ∧ NegSobolev (kernelDiv (interaction j + τ)) := by
  obtain ⟨hk,hd⟩ := (repulsive_pair j).membership
  exact ⟨hk.add h.kernel_mem, h.solenoidal.div_add_mem hd⟩

theorem Transverse.reference (hT : 0 < T) (σ : ℝ) :
    CompactFluxEquation (interaction j + τ) F (fun _ _ => 1) e σ T := by
  have hr := uniform_reference d T
  have hf := uniform_torusFlux (h.mem e).1 h.field σ T
  exact (hf.interior.spaceTime hT le_rfl hr (referenceExponent_mem d)
    (h.mem e).1 (h.mem e).2 e.orthonormal h.field).compact

theorem Transverse.tangent (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 (interaction j) σ σ T)
    (hs : s ∈ Icc 0 T) :
    TangentToLaw τ (ρ s) ∧ TangentField F e (ρ s) := by
  have ht {m : Fin d} (hne : j ≠ m) := flat_path e.orthonormal hσ hp hN hT hs hne
  constructor
  · intro m
    by_cases hx : j = m
    · subst m
      exact Or.inl h.kernel_zero
    · exact Or.inr (ht hx)
  · intro m
    by_cases hx : j = m
    · subst m
      exact Or.inl h.field_zero
    · exact Or.inr (ht hx)

/-- All the quantitative conclusions hold for the very same density
and weak gradient, even for a perturbation picked after the solution. -/
theorem Transverse.solution (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 (interaction j) σ σ T) :
    Proposition1Solution (fun _ => 1) ρ w e F 0 (interaction j + τ) σ σ T ∧
    Theorem1 ρ (fun _ _ => 1) e F 0 (interaction j + τ) T σ σ 1 := by
  obtain ⟨hk,hd⟩ := (repulsive_pair j).membership
  have hv := hp.add_solenoidal hN hT hσ le_rfl e (by simp [absoluteKL,densityKL])
    hk hd (zero_field e) h.kernel_mem h.solenoidal h.field (uniform_path e.orthonormal hσ hp hN hT)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => h.tangent e hN hT hσ hp hs)
  rw [zero_add] at hv
  exact ⟨hv, theorem1_compact hN hT hσ le_rfl zero_lt_one e (h.mem e).1 (h.mem e).2
    h.field (uniform_reference d T) (h.reference e hT σ) ⟨w,hv.toCompactEntropySolution⟩⟩

end Checks.Repulsion

end JabinWang
