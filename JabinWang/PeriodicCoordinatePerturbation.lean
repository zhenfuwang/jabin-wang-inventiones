import JabinWang.PeriodicCoordinateSolution
import JabinWang.CompactOfPrefixes
import JabinWang.CurrentEquation

/-!
# Existence of transverse perturbations on open and closed time intervals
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

namespace CoordinateSolution

variable (h : CoordinateSolution c p ρ w e₀ H K θ σ T) (ha : TransverseDrift c e₀ G τ)
include h ha

theorem equation (ht : t ∈ Icc 0 T) (hi : ParticleCurrent ρ G t) :
    ParticleEquationAt ρ ρ e₀ (smoothField e₀ H + G) (functionKernel K + τ) σ t := by
  have hc : ∀ᵐ s ∂volume.restrict (Icc 0 t), UniformComplement c (ρ s) :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hs => h.uniform (Icc_subset_Icc_right ht.2 hs)
  have hz := null_of_coordinates h.solution.measurable h.solution.nonneg ha.field ha.field_zero
    hc hi (right_mem_Icc.mpr ht.1)
  obtain ⟨hk,hd⟩ := h.coefficients.membership
  have hv := h.solution.testing h.positive e₀.orthonormal h.resolved.selected.finite
    h.solution.nonneg h.solution.mass
  have hl := hv.limitsAt e₀.orthonormal (kernelSplit_chosen (hk.add ha.kernel)
    (ha.solenoidal.div_add_mem hd)) ht (h.solution.nine t ht).1.fisher
  exact (h.solution.equation_at t ht).add_tangent h.solution.measurable h.solution.nonneg ht.1
    (fun _ hs => h.solution.mass _ (Icc_subset_Icc_right ht.2 hs))
    (hc.mono fun _ hs => ha.tangent hs) hk hd ha.kernel ha.solenoidal e₀.orthonormal hz hl.1

theorem compact (hi : ∀ t ∈ Ioo 0 T, ParticleCurrent ρ G t) :
    CompactEntropySolution ρ w e₀ (smoothField e₀ H + G) (classicalDivergence H)
      (functionKernel K + τ) σ T := by
  refine ⟨h.solution.toProbabilityData,compact_of_prefixes (μ := ρ) h.time (fun t ht =>
    h.equation ha (Ioo_subset_Icc_self ht) (hi t ht)),h.solution.gradient,
    h.solution.measurableGradient,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simpa only [ExtendedDissipation,ha.solenoidal.div_add_action] using h.solution.inequality s hs

theorem proposition (hi : ParticleCurrent ρ G T) :
    Proposition1Solution p ρ w e₀ (smoothField e₀ H + G) (classicalDivergence H)
      (functionKernel K + τ) θ σ T := by
  have hv := (ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun _ hs => h.uniform hs
  exact h.solution.add_tangent h.particles h.time h.viscosity h.lower e₀ h.finite
    h.coefficients.membership.1 h.coefficients.membership.2 ha.kernel ha.solenoidal
    (hv.mono fun _ hs => ha.tangent hs)
    (fun _ hs => null_of_coordinates h.solution.measurable h.solution.nonneg ha.field ha.field_zero
      hv hi hs) (h.coefficients.field_add e₀.orthonormal ha.field)

theorem exact (hi : ParticleCurrent ρ G T) :
    ExactSolution (Retained c) ρ ρ w e₀ (smoothField e₀ H + G) (classicalDivergence H)
      (functionKernel K + τ) H K σ T :=
  exact_of_proposition e₀ h.time.le h.positive.le (h.coefficients.model_add e₀.orthonormal ha)
    (h.proposition ha hi) h.finite h.initial.determines

theorem of_potential (hg : AbsolutePotential (fun x => ‖G x‖)) :
    Proposition1Solution p ρ w e₀ (smoothField e₀ H + G) (classicalDivergence H)
      (functionKernel K + τ) θ σ T :=
  h.proposition ha (potential_current e₀ h.solution h.time.le h.positive h.finite ha.field hg)

end CoordinateSolution

end PeriodicFlow

end JabinWang
