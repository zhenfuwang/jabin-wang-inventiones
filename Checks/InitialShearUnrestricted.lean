import Checks.InitialShearEvolution
import JabinWang.MultiplierExistence
import Checks.Flux
import Checks.FirstOrder

/-!
# An unbounded external shear with arbitrary interactions
-/

namespace JabinWang
namespace Checks.InitialShear

open MeasureTheory Set Real PeriodicFlow
open scoped ENNReal Topology RealInnerProductSpace

variable {N k : ℕ} {T σ s : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

open Existence Repulsion Filter

variable {μ : ℝ → Config N 2 → ℝ}
  {v : Fin N → SpaceTime N 2 → EuclideanSpace ℝ (Fin 2)}

variable {κ : KernelDistribution 2}

theorem potential : AbsolutePotential (fun x => ‖shearField singularProfile x‖) := by
  simp only [shearField_norm,Real.norm_eq_abs]
  exact (coordinate_multiplier singularProfile_integrable (1 : Fin 2)).absolute.absolutePotential

theorem unrestricted_reference (hT : 0 < T) (σ : ℝ)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    CompactFluxEquation κ (shearField singularProfile) (fun _ _ => 1) shearBasis σ T := by
  have hF := (singularShear_current 1).1
  exact ((uniform_torusFlux hk hF σ T).interior.spaceTime hT le_rfl (uniform_reference 2 T)
    (referenceExponent_mem 2) hk hd shearBasis_orthonormal hF).compact

/-- The two divergent limits and the finite integrated current hold
for every entropy solution. No invariance of the interaction under
horizontal translations, or uniqueness of the solution, is assumed. -/
theorem weak_current (hT : 0 < T) (hσ : 0 < σ)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (h : CompactEntropySolution μ v shearBasis (shearField singularProfile) 0 κ σ T)
    (hi : μ 0 =ᵐ[base N 2] initial N 1) (i : Fin N) : Current μ T i := by
  have hN : 0 < N := Fin.pos i
  have h₀ : absoluteKL (base N 2) (μ 0) ≠ ∞ :=
    (densityKL_congr hi (ae_eq_refl _)).trans_ne
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (finite hN (1 : Fin 2)).2)
  obtain ⟨q,hv,_,_,hc,hl,_⟩ := h.selection_of_absolute hN hT hσ
    (EuclideanSpace.basisFun (Fin 2) ℝ) hk hd (singularShear_current 1).1 potential h₀
  exact Current.of_law hT hv hl (hv.initial.symm.trans hi) i (hc i).norm

/-- The particle interaction may be any distribution satisfying both
negative Sobolev hypotheses of Theorem 1. -/
theorem unrestricted (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    ∃ ρ w, Proposition1Solution (initial N 1) ρ w shearBasis (shearField singularProfile)
        0 κ σ σ T ∧
      Theorem1 ρ (fun _ _ => 1) shearBasis (shearField singularProfile) 0 κ T σ σ 1 ∧
      (∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume 2) (ρ s)) ∧
      ∀ i, Current ρ T i := by
  have hi := finite hN (1 : Fin 2)
  obtain ⟨q,w,h,hc,ha⟩ := theorem1_from_initial_of_absolute hN hT hσ le_rfl
    (EuclideanSpace.basisFun (Fin 2) ℝ) hk hd (singularShear_current 1).1 potential
    hi.1.nonneg hi.1.mass (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi.2)
  have ht := ha one_pos (uniform_reference 2 T) (unrestricted_reference hT σ hk hd)
  exact ⟨q,w,h,ht.1,h.symmetric (symmetric _ _),
    fun i => Current.of_law hT
      ⟨h.measurable,h.measurable,ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩
      h.limit h.initial_law i (hc i).norm⟩

end Checks.InitialShear

end JabinWang
