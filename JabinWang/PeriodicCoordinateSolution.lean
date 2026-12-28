import JabinWang.PeriodicCoordinateCoefficients

/-!
# A common evolution for coordinate drifts and nonuniform initial laws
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

/-- The smooth evolution, chosen independently of the transverse terms. -/
structure CoordinateSolution (c : Fin m ↪ Fin d) (p : Config N d → ℝ)
    (ρ : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E)
    (e₀ : OrthonormalBasis (Fin d) ℝ E) (H K : Fin d → Cell d → ℝ)
    (θ σ T : ℝ) : Prop where
  particles : 0 < N
  time : 0 < T
  viscosity : 0 < θ
  lower : θ ≤ σ
  coefficients : CoordinateCoefficients c H K
  finite : absoluteKL (base N d) p ≠ ∞
  initial : UniformComplement c p
  solution : Proposition1Solution p ρ w e₀ (smoothField e₀ H)
    (classicalDivergence H) (functionKernel K) θ σ T
  resolved : ExactSolution (Retained c) ρ ρ w e₀ (smoothField e₀ H)
    (classicalDivergence H) (functionKernel K) H K σ T

theorem coordinate_solution (hN : 0 < N) (ht : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e₀ : OrthonormalBasis (Fin d) ℝ E) (hb : CoordinateCoefficients c H K)
    (hi : absoluteKL (base N d) p ≠ ∞) (h : UniformComplement c p) :
    ∃ ρ w, CoordinateSolution c p ρ w e₀ H K θ σ T := by
  obtain ⟨u,hm,hu,hmass,he⟩ := h
  have hn : ∀ᵐ x ∂base N d, 0 ≤ p x := he.mono fun _ hx => (hu _).trans_eq hx.symm
  have hp := (integral_congr_ae he).trans ((integral_preserving (project_measure c) hm).trans hmass)
  obtain ⟨ρ,w,hp'⟩ := proposition1 hN ht hθ hle e₀ hb.membership.1 hb.membership.2
    (hb.field e₀.orthonormal) (smooth_field_bounded e₀.orthonormal hb.external) hn hp hi
  have hc : UniformComplement c p := ⟨u,hm,hu,hmass,he⟩
  exact ⟨ρ,w,hN,ht,hθ,hle,hb,hi,hc,hp',exact_of_proposition e₀ ht.le (hθ.trans_le hle).le
    (hb.model e₀.orthonormal) hp' hi hc.determines⟩

namespace CoordinateSolution

variable (h : CoordinateSolution c p ρ w e₀ H K θ σ T)
include h

theorem positive : 0 < σ := h.viscosity.trans_le h.lower

theorem uniform (ht : t ∈ Icc 0 T) : UniformComplement c (ρ t) :=
  h.resolved.path.uniformComplement ht

theorem identifies (ha : TransverseDrift c e₀ G τ)
    (hu : CompactEntropySolution μ v e₀ (smoothField e₀ H + G) (classicalDivergence H)
      (functionKernel K + τ) σ T) (hi : μ 0 =ᵐ[base N d] p) : Identifies μ ρ v w T :=
  h.resolved.identifies e₀ h.particles h.time h.positive
    (h.coefficients.membership.1.add ha.kernel)
    (ha.solenoidal.div_add_mem h.coefficients.membership.2)
    (h.coefficients.field_add e₀.orthonormal ha.field)
    (h.coefficients.model_add e₀.orthonormal ha) hu (hi.trans h.solution.initial_law.symm)

theorem stable (h' : CoordinateSolution c q μ v e₀ H K θ σ T) (ht : t ∈ Icc 0 T) :
    (∫ x, ‖(ρ t - μ t) x‖ ∂base N d)^2 / 8 ≤ jensenShannon (ρ t) (μ t) ∧
      jensenShannon (ρ t) (μ t) ≤ jensenShannon (ρ 0) (μ 0) :=
  h.resolved.path.coordinate_contraction h'.resolved.path ht

end CoordinateSolution

end PeriodicFlow

end JabinWang
