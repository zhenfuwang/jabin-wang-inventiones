import Checks.Remark1
import JabinWang.SingleParticleExistence
import JabinWang.MarginalSquareRate

/-!
# An entropy solution with loss of second-order regularity on every prefix
-/

namespace JabinWang

open MeasureTheory Set ShearRegularity Inviscid
open scoped ENNReal RealInnerProductSpace

namespace Checks.Remark1

variable {T σ c B C : ℝ} {κ : KernelDistribution 2} {r : ℝ → Cell 2 → ℝ}

open SingleParticle

theorem initial_entropy : absoluteKL (torusVolume 2) initial ≠ ∞ := by
  obtain ⟨ht,hl,hm,_⟩ := initial_data
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (absoluteKL_le_square
    (ae_of_all _ fun x => le_trans (by norm_num) (hl x)) hm (ht.memLp_top_cell.mono_exponent le_top))

/-- The singular shear admits an entropy solution with the prescribed
smooth density, in the absence of interactions. -/
theorem exists_weak (hT : 0 < T) (hσ : 0 < σ) :
    ∃ r G, ScalarEntropySolution initial r G shearBasis (shearField singularProfile) 0 σ T := by
  have hf : BoundedDivergence (shearField singularProfile) 0 shearBasis :=
    profile.divergence shearBasis_orthonormal
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  exact existence e hT hσ hf (FieldMultiplier.of_absolute e hf InitialShear.potential)
    (ae_of_all _ fun x => le_trans (by norm_num) (initial_data.2.1 x))
    initial_data.2.2.1 initial_entropy

/-- The obstruction holds on every positive prefix, for every possible
choice of the entropy solution, with arbitrary lower-bound parameter. -/
theorem loss_on_prefix {G : ℝ × Cell 2 → EuclideanSpace ℝ (Fin 2)}
    (h : ScalarEntropySolution initial r G shearBasis (shearField singularProfile) 0 σ T)
    {s : ℝ} (hs : s ∈ Ioc 0 T) (c : ℝ) :
    ¬ TorusReferenceData r s c :=
  no_second_order hs.1 NegSobolev.zero DivergenceFreeKernel.zero.div_mem
    (h.equation s ⟨hs.1.le,hs.2⟩).compact h.initial

theorem weak_without_second_order (hT : 0 < T) (hσ : 0 < σ) :
    ∃ r G, ScalarEntropySolution initial r G shearBasis (shearField singularProfile) 0 σ T ∧
      ∀ s ∈ Ioc 0 T, ∀ c : ℝ, ¬ TorusReferenceData r s c := by
  obtain ⟨r,G,h⟩ := exists_weak hT hσ
  exact ⟨r,G,h,fun _ hs => loss_on_prefix h hs⟩

end Checks.Remark1

end JabinWang
