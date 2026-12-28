import JabinWang.PeriodicCoordinatePath
import JabinWang.PeriodicCoordinateDynamics
import JabinWang.PeriodicCoordinateModel
import JabinWang.PeriodicWellPosed

/-!
# Smooth coefficients on retained coordinates and transverse perturbations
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

/-- A smooth comparison system whose coefficients read only the
retained spatial coordinates. Its vector values may have all components. -/
structure CoordinateCoefficients (c : Fin m ↪ Fin d) (H K : Fin d → Cell d → ℝ) : Prop where
  external : ∀ j, PeriodicTest (H j)
  interaction : ∀ j, PeriodicTest (K j)
  external_dep : ∀ j, DependsOn c (H j)
  interaction_dep : ∀ j, DependsOn c (K j)
  centered : ∀ j, (∫ x, K j x ∂torusVolume d) = 0

/-- The components in the retained directions vanish. The interaction
may be distributional, and the added field need not be bounded. -/
structure TransverseDrift (c : Fin m ↪ Fin d) (e : Fin d → E)
    (G : Cell d → E) (τ : KernelDistribution d) : Prop where
  field : BoundedDivergence G 0 e
  field_zero : ∀ j, fieldComponent G e (c j) =ᵐ[torusVolume d] 0
  kernel : NegSobolev τ
  solenoidal : DivergenceFreeKernel τ
  kernel_zero : ∀ j ψ, PeriodicTest ψ → τ (c j) ψ = 0

theorem TransverseDrift.tangent (h : TransverseDrift c e G τ)
    (hp : UniformComplement c p) : TangentToLaw τ p := by
  intro j
  by_cases hj : j ∈ range c
  · obtain ⟨l,rfl⟩ := hj
    exact Or.inl (h.kernel_zero l)
  exact Or.inr (hp.flat hj)

namespace CoordinateCoefficients

variable (h : CoordinateCoefficients c H K)
include h

theorem membership :
    NegSobolev (functionKernel K) ∧ NegSobolev (kernelDiv (functionKernel K)) :=
  smooth_kernel_membership h.interaction h.centered

theorem field (he : Orthonormal ℝ e) : BoundedDivergence (smoothField e H) (classicalDivergence H) e :=
  smooth_field_divergence he h.external

theorem model (he : Orthonormal ℝ e) :
    ObservedModel (N := N) (Retained c) e (smoothField e H) (classicalDivergence H)
      (functionKernel K) H K :=
  (DriftModel.smooth h.external h.interaction).coordinates h.external_dep h.interaction_dep
    fun _ => ⟨EventuallyEq.of_eq (smooth_component he H _),fun _ _ => rfl⟩

theorem field_add (he : Orthonormal ℝ e) (hg : BoundedDivergence G 0 e) :
    BoundedDivergence (smoothField e H + G) (classicalDivergence H) e := by
  simpa only [add_zero] using (h.field he).add hg

theorem model_add (he : Orthonormal ℝ e) (ha : TransverseDrift c e G τ) :
    ObservedModel (N := N) (Retained c) e (smoothField e H + G) (classicalDivergence H)
      (functionKernel K + τ) H K := by
  refine ((DriftModel.smooth h.external h.interaction).add ha.solenoidal).coordinates
    h.external_dep h.interaction_dep (fun j => ⟨?_,?_⟩)
  · filter_upwards [ha.field_zero j] with x hx
    change ⟪smoothField e H x + G x,e (c j)⟫ = _
    rw [inner_add_left,show ⟪G x,e (c j)⟫ = 0 from hx,add_zero]
    exact congrFun (smooth_component he H _) x
  · intro ψ hψ
    simp [functionKernel,ha.kernel_zero _ ψ hψ]

end CoordinateCoefficients

end PeriodicFlow

end JabinWang
