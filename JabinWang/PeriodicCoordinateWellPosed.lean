import JabinWang.PeriodicCoordinateCriteria

/-!
# Well-posedness for transverse perturbations with an absolute potential
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

variable {μ ν : ℝ → Config N d → ℝ} {v : Fin N → SpaceTime N d → E}
  {G : Cell d → E} {f' : Cell d → ℝ} {θ : ℝ}

variable {A : (Config N d → ℝ) → Prop} {ξ : ℝ → Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d}

variable {e₀ : OrthonormalBasis (Fin d) ℝ E}

/-- A single law realizes Proposition 1 for all admissible perturbations
in the omitted directions. The same law identifies all weak solutions,
including for perturbations without an absolute potential. -/
theorem coordinate_well_posed (hN : 0 < N) (ht : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e₀ : OrthonormalBasis (Fin d) ℝ E) (hb : CoordinateCoefficients c H K)
    (hi : absoluteKL (base N d) p ≠ ∞) (hp : UniformComplement c p) :
    let F := smoothField e₀ H
    let f := classicalDivergence H
    let κ := functionKernel K
    ∃ ρ w, CoordinateSolution c p ρ w e₀ H K θ σ T ∧
      (∀ t ∈ Icc 0 T, UniformComplement c (ρ t)) ∧
      ∀ G τ, TransverseDrift c e₀ G τ →
        (∀ μ v, CompactEntropySolution μ v e₀ (F+G) f (κ+τ) σ T →
          μ 0 =ᵐ[base N d] p → Identifies μ ρ v w T) ∧
        ((∃ μ, EntropySolution μ e₀ (F+G) f (κ+τ) σ T ∧ μ 0 =ᵐ[base N d] p) ↔
          ∀ t ∈ Ioo 0 T, ParticleCurrent ρ G t) ∧
        (AbsolutePotential (fun x => ‖G x‖) →
          Proposition1Solution p ρ w e₀ (F+G) f (κ+τ) θ σ T ∧
          ExactSolution (Retained c) ρ ρ w e₀ (F+G) f (κ+τ) H K σ T) := by
  intro F f κ
  obtain ⟨ρ,w,h⟩ := coordinate_solution hN ht hθ hle e₀ hb hi hp
  refine ⟨ρ,w,h,fun _ hs => h.uniform hs,fun G τ ha =>
    ⟨fun _ _ => h.identifies ha,h.existence_iff ha,fun hg => ?_⟩⟩
  exact ⟨h.of_potential ha hg,h.exact ha
    (potential_current e₀ h.solution ht.le h.positive hi ha.field hg)⟩

end PeriodicFlow

end JabinWang
