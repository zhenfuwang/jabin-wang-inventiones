import JabinWang.ShearUnitTime
import JabinWang.ExistenceSystemLimit
import JabinWang.ExistenceProjectedLimit

/-!
# Recovering the speed from the distributional divergence assumption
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

structure Speed (g : Cell m → ℝ) : Prop where
  measurable : Measurable g
  periodic : ∀ z : Fin m → ℤ, Function.Periodic g (fun j => (z j : ℝ))
  integrable : Integrable g (torusVolume m)

theorem Speed.divergence (h : Speed g) (he : Orthonormal ℝ e) :
    BoundedDivergence (field e g) 0 e :=
  Shear.divergence he h.measurable h.periodic h.integrable

theorem field_component (he : Orthonormal ℝ e) (g : Cell m → ℝ) (x : Cell (m+1)) :
    ⟪field e g x,e 0⟫ = g (transverse x) := by
  simp [field,real_inner_smul_left,orthonormal_iff_ite.mp he]

/-- The weak divergence hypothesis alone gives a measurable periodic
integrable speed. The integrability follows from testing on the torus. -/
theorem speed_of_divergence (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    {f : Cell (m+1) → ℝ} (h : BoundedDivergence (field e g) f e) : Speed g := by
  let j : Cell m → Cell (m+1) := fun y => Fin.cons (α := fun _ => ℝ) 0 y
  have hj : Measurable j := by
    refine measurable_pi_lambda _ fun i => ?_
    cases i using Fin.cases with
    | zero => exact measurable_const
    | succ i => simpa only [j,Fin.cons_succ] using (measurable_pi_apply i (X := fun _ => ℝ))
  have hj' (y) : transverse (j y) = y := funext fun i => Fin.cons_succ _ _ _
  have hm : Measurable g := by
    have hm' : StronglyMeasurable (fun y => ⟪field e g (j y),e 0⟫) :=
      (h.measurable.comp_measurable hj).inner stronglyMeasurable_const
    simpa only [field_component e.orthonormal,hj'] using hm'.measurable
  refine ⟨hm,?_,?_⟩
  · intro z y
    let v := Fin.cons (α := fun _ => ℤ) 0 z
    have he : transverse (j y + fun i => (v i : ℝ)) = y + fun i => (z i : ℝ) := by
      ext i
      simp only [transverse,j,v,Pi.add_apply,Fin.cons_succ]
    have hp := congrArg (fun a => ⟪a,e 0⟫) (h.periodic v (j y))
    simpa only [field_component e.orthonormal,he,hj'] using hp
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  apply ((transverse_preserving m).integrable_comp hm.norm.aestronglyMeasurable).mp
  simpa only [norm_field e.orthonormal,Function.comp_def] using h.norm_integrable e

theorem Speed.cut (h : Speed g) (n : ℕ) : Speed (truncate g n) := by
  refine ⟨truncate_measurable h.measurable n,?_,truncate_integrable h.measurable h.integrable n⟩
  intro z y
  simp only [truncate,h.periodic z y]

theorem Speed.bounded (h : Speed g) (he : Orthonormal ℝ e) (n : ℕ) :
    MemLp (field e (truncate g n)) ∞ (torusVolume (m+1)) := by
  refine memLp_top_of_bound ((h.cut n).divergence he).measurable.aestronglyMeasurable n ?_
  filter_upwards with x
  rw [norm_field he]
  exact Existence.truncate_bound g n _

end

end Shear

end JabinWang
