import JabinWang.ShearRegularity
import Checks.InitialShearUnrestricted

/-!
# An explicit regularity obstruction under a divergence-free drift
-/

namespace JabinWang

open MeasureTheory Set ShearRegularity Inviscid
open scoped ENNReal RealInnerProductSpace

namespace Checks.Remark1

variable {T σ c B C : ℝ} {κ : KernelDistribution 2} {r : ℝ → Cell 2 → ℝ}

noncomputable def speed (x : Cell 2) : ℝ := singularProfile (x 1)

theorem profile : Profile 0 speed := by
  refine ⟨singularProfile_measurable.comp (measurable_pi_apply 1), ?_,
    singularProfile_cell_integrable, ?_⟩
  · exact fun b x => singularProfile_periodic (b 1) (x 1)
  intro s x
  simp [speed]

noncomputable def initial : Cell 2 → ℝ := datum 0 (1/2)

theorem initial_data :
    PeriodicTest initial ∧ (∀ x, 1/2 ≤ initial x) ∧ (∫ x, initial x ∂torusVolume 2) = 1 ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ≥0∞, TorusSobolevAt initial p M := by
  refine ⟨datum_test _ _,fun x => ?_,datum_mass _ _,datum_bounds _ _⟩
  exact le_trans (by norm_num) (datum_lower 0 (1/2) x)

theorem no_second_order (hT : 0 < T)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (heq : CompactFluxEquation κ (shearField singularProfile) r shearBasis σ T)
    (h0 : r 0 =ᵐ[torusVolume 2] initial) : ¬ TorusReferenceData r T c := by
  intro hr
  have hi := profile.mem_of_data hT (a := 1/2) (by norm_num) hr shearBasis_orthonormal
    hk hd heq h0
  exact singularProfile_cell_not_memLp (hi.mono_exponent (by norm_num))

theorem no_inviscid_lipschitz (hT : 0 < T)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (heq : CompactFluxEquation κ (shearField singularProfile) r shearBasis 0 T)
    (h0 : r 0 =ᵐ[torusVolume 2] initial) : ¬ W1Reference r T c B C := by
  intro hr
  have hi := profile.bounded_of_inviscid hT (a := 1/2) (by norm_num) hr
    shearBasis_orthonormal hk hd heq h0
  exact singularProfile_cell_not_memLp (hi.mono_exponent le_top)

/-- The field and the interaction are fixed. The uniform data give a
regular reference, but another smooth positive datum cannot propagate
the regularity in Theorem 1 even for a short interval. -/
theorem contrast (hT : 0 < T) (σ : ℝ)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    BoundedDivergence (shearField singularProfile) 0 shearBasis ∧
    (TorusReference (d := 2) (fun _ _ => 1) T 1 ∧
      CompactFluxEquation κ (shearField singularProfile) (fun _ _ => 1) shearBasis σ T) ∧
    ¬ ∃ (r : ℝ → Cell 2 → ℝ) (c : ℝ), r 0 =ᵐ[torusVolume 2] initial ∧ TorusReference r T c ∧
        CompactFluxEquation κ (shearField singularProfile) r shearBasis σ T := by
  refine ⟨profile.divergence shearBasis_orthonormal,
    ⟨uniform_reference 2 T, InitialShear.unrestricted_reference hT σ hk hd⟩, ?_⟩
  rintro ⟨r,c,h0,hr,heq⟩
  exact no_second_order hT hk hd heq h0 (hr.data (referenceExponent_mem 2)).1

end Checks.Remark1

end JabinWang
