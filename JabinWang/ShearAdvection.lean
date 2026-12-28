import JabinWang.ShearTruncations

/-!
# The external shear term in the limiting weak equation
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff
open Existence (System Population Initial Test PopulationLimit law region
  dx dx_moving truncate truncate_measurable truncate_integrable truncate_top
  moving_top density_initial density_law)

noncomputable section

variable {m N : ℕ} {T σ θ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}
  {κ : KernelDistribution (m+1)}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}

variable {P : Initial N (m+1)} {v : Population N (m+1) T}
  {φ : Slab N m → ℝ} {q : ℕ → Population N (m+1) T} {L : Ultrafilter ℕ}

def advection (g : Cell m → ℝ) (φ : Slab N m → ℝ) (z : Slab N m) :=
  ∑ i, g (readSite i z) * dx i 0 φ z

theorem regular_decomposition (he : Orthonormal ℝ e) (g : Cell m → ℝ) (σ : ℝ)
    (φ : Slab N m → ℝ) (z : Slab N m) :
    regularParticleTest e (field e g) σ φ z =
      regularParticleTest e 0 σ φ z + advection g φ z := by
  simp only [regularParticleTest,Pi.zero_apply,inner_zero_left,Finset.sum_const_zero,add_zero]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [field,real_inner_smul_left,real_inner_comm]
  simp [movingTest,configurationTest,dx,jointPartial,sum_inner,real_inner_smul_left,
    orthonormal_iff_ite.mp he,readSite,observe_apply]

theorem advection_integral (hφ : MovingConfiguration φ) (hg : Measurable g)
    (hi : Admissible P.p g σ T)
    (hv : ∀ i, (law v T).map (readSite i) = heatMeasure (site i P.p) σ T) :
    Integrable (advection g φ) (law v T) ∧
    (∫ z, advection g φ z ∂law v T) =
      ∑ i, ∫ z, g (readSite i z) * dx i 0 φ z ∂law v T := by
  have hu (i) (_ : i ∈ Finset.univ) := Existence.projected_integrable
    (readSite_continuous m i).measurable (hv i) (moving_top T (dx_moving hφ i 0)) hg (hi i)
  exact ⟨integrable_finset_sum _ hu,integral_finset_sum _ hu⟩

theorem Admissible.cut (h : Admissible p g σ T) (hg : Measurable g) (n : ℕ) :
    Admissible p (truncate g n) σ T := fun i => truncate_integrable hg (h i) n

theorem advection_limit (hl : PopulationLimit L q v) (hL : (L : Filter ℕ) ≤ atTop)
    (hφ : MovingConfiguration φ) (hg : Measurable g) (hi : Admissible P.p g σ T)
    (hq : ∀ n i, (law (q n) T).map (readSite i) = heatMeasure (site i P.p) σ T) :
    Tendsto (fun n => ∫ z, advection (truncate g n) φ z ∂law (q n) T) L
      (𝓝 (∫ z, advection g φ z ∂law v T)) := by
  have hv := fun i => hl.projection (readSite_continuous m i).measurable (fun n => hq n i)
  have hn (n) := (advection_integral hφ (truncate_measurable hg n)
    (hi.cut hg n) (hq n)).2
  simp only [hn,(advection_integral hφ hg hi hv).2]
  exact tendsto_finset_sum _ fun i _ => hl.truncated
    (readSite_continuous m i).measurable (fun n => hq n i)
    (moving_top T (dx_moving hφ i 0)) hg (hi i) (j := id) (tendsto_id.mono_left hL)

end

end Shear

end JabinWang
