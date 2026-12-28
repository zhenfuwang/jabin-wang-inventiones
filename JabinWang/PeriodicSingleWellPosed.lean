import JabinWang.PeriodicSingleCurrent
import JabinWang.PeriodicCoordinateCriteria

/-!
# Arbitrary transverse drifts with one retained direction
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

/-- With only one retained component the current condition is automatic.
The initial density in that coordinate may depend on all particle
labels. All the perturbations share one gradient and one strong path. -/
theorem single_well_posed (hN : 0 < N) (ht : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e₀ : OrthonormalBasis (Fin d) ℝ E) (hb : CoordinateCoefficients (singleAxis j) H K)
    (hi : absoluteKL (base N d) p ≠ ∞) (hp : UniformComplement (singleAxis j) p) :
    let F := smoothField e₀ H
    let f := classicalDivergence H
    let κ := functionKernel K
    ∃ ρ w, CoordinateSolution (singleAxis j) p ρ w e₀ H K θ σ T ∧
      (∀ t ∈ Icc 0 T, UniformComplement (singleAxis j) (ρ t)) ∧
      (∀ u, Integrable u (torusVolume d) → ∀ i : Fin N,
        Integrable (fun z => u (z.2 i) : SpaceTime N d → ℝ) (particleLaw (base N d) ρ T)) ∧
      ∀ G τ, TransverseDrift (singleAxis j) e₀ G τ →
        ParticleCurrent ρ G T ∧
        Proposition1Solution p ρ w e₀ (F+G) f (κ+τ) θ σ T ∧
        ExactSolution (Retained (singleAxis j)) ρ ρ w e₀ (F+G) f (κ+τ) H K σ T ∧
        ∀ μ v, CompactEntropySolution μ v e₀ (F+G) f (κ+τ) σ T →
          μ 0 =ᵐ[base N d] p → Identifies μ ρ v w T := by
  intro F f κ
  obtain ⟨ρ,w,h⟩ := coordinate_solution hN ht hθ hle e₀ hb hi hp
  exact ⟨ρ,w,h,fun _ hs => h.uniform hs,fun _ hi => h.integrable hi,fun _ _ ha =>
    ⟨h.current ha.field,h.proposition ha (h.current ha.field),
      h.exact ha (h.current ha.field),fun _ _ => h.identifies ha⟩⟩

end PeriodicFlow

end JabinWang
