import Checks.RepulsionSimultaneous
import Checks.LineSingular
import Checks.Drift.Shear

/-!
# A compressible interaction with a line singularity and an unbounded external shear
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Filter Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace Topology

variable {N : ℕ} {σ T s : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

noncomputable def singularInteraction : KernelDistribution 2 :=
  interaction 1 + lineKernel

theorem shear_line : Transverse 1 shearBasis (shearField singularProfile) lineKernel := by
  refine ⟨lineKernel_mem, lineKernel_solenoidal, fun _ _ => by simp [lineKernel],
    (singularShear_current 1).1, ae_of_all _ fun x => ?_⟩
  simp [fieldComponent, shearField, real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal]

theorem singular_mem : NegSobolev singularInteraction ∧ NegSobolev (kernelDiv singularInteraction) :=
  Transverse.mem (EuclideanSpace.basisFun (Fin 2) ℝ) shear_line

theorem singular_horizontal (φ : Cell 2 → ℝ) :
    singularInteraction 0 φ = lineKernel 0 φ := by
  simp [singularInteraction, interaction, functionKernel, kernel]

theorem no_density :
    ¬ ∃ g : Cell 2 → ℝ, Integrable g (torusVolume 2) ∧
      ∀ φ, PeriodicTest φ → singularInteraction 0 φ = ∫ x, g x * φ x ∂torusVolume 2 := by
  simpa only [singular_horizontal] using lineKernel_not_integrable

theorem singular_vertical (φ : Cell 2 → ℝ) :
    singularInteraction 1 φ = ∫ x, 4 * π * sine 1 x * φ x ∂torusVolume 2 := by
  simp [singularInteraction, interaction, functionKernel, kernel, lineKernel]

/-- The solenoidal line component does not eliminate the compressible
mode. Its divergence has a nonzero Fourier coefficient. -/
theorem singular_divergence :
    kernelDiv singularInteraction () (repulsiveCosine 1) = -4 * π ^ 2 := by
  have he (x : Cell 2) :
      gibbsKernel (repulsiveCosine 1) 1 x * cellPartial 1 (repulsiveCosine 1) x =
        8 * π^2 * sine 1 x ^ 2 := by
    have hx := kernel 1 1 x
    simp only [gibbsKernel,if_true] at hx
    rw [kernel,if_pos rfl]
    linear_combination 2 * π * sine 1 x * hx
  rw [singularInteraction, lineKernel_solenoidal.div_add _ (repulsive_pair 1).test]
  simp only [kernelDiv, Fin.sum_univ_two,interaction,functionKernel,he,integral_const_mul,
    (sin_mode 1).second]
  simp [kernel]
  ring

theorem compressible : ¬ DivergenceFreeKernel singularInteraction := by
  intro h
  have he := h _ (repulsive_pair 1).test
  rw [singular_divergence] at he
  exact (mul_ne_zero (by norm_num : (-4:ℝ) ≠ 0) (pow_ne_zero 2 pi_ne_zero)) he

theorem shear_along_particle
    (hp : Proposition1Solution (fun _ => 1) ρ w shearBasis (shearField singularProfile)
      0 singularInteraction σ σ T)
    (he : SharpEvolution ρ σ T) (hs : s ∈ Ioc 0 T) (i : Fin N) :
    let μ := particleLaw (base N 2) ρ s
    let v := fun z : ℝ × (Fin N → Cell 2) => shearField singularProfile (z.2 i)
    Integrable v μ ∧ ¬ MemLp v 2 μ := by
  intro μ v
  have hf := shear_line.field.measurable
  have hn (t) (ht : t ∈ Icc 0 s) := hp.mass t (Icc_subset_Icc_right hs.2 ht)
  have hu : UniformCoordinates ρ s := (ae_restrict_mem measurableSet_Icc).mono
    (fun t ht => he.singleton t (Icc_subset_Icc_right hs.2 ht))
  have hi : Integrable (shearField singularProfile) (torusVolume 2) := by
    apply (integrable_norm_iff hf.aestronglyMeasurable).mp
    simpa only [shearField_norm] using singularProfile_cell_integrable.norm
  have hq (q : ℝ≥0∞) := hu.memLp_lift_iff (q := q) hp.measurable hp.nonneg hn hs.1 hf i
  exact ⟨memLp_one_iff_integrable.mp ((hq 1).mpr (memLp_one_iff_integrable.mpr hi)),
    fun h => shearField_not_memLp singularProfile_measurable singularProfile_cell_not_memLp
      ((hq 2).mp h)⟩

end Checks.Repulsion

end JabinWang
