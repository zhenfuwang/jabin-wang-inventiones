import JabinWang.ObservedCancellation
import JabinWang.ConvolutionSplit
import JabinWang.PartnerAction
import JabinWang.CellConvolution

/-!
# Mean-field terms after transposing the pair variables
-/

namespace JabinWang

open MeasureTheory Filter Set FirstOrder
open Finset
open scoped RealInnerProductSpace Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u : Fin N → ℝ × (Fin N → Cell d) → E}
  {μ : Measure (ℝ × (Fin N → Cell d))} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K B G c : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}

namespace RelativeFlow.State

theorem probability (hr : State r g c G) : IsProbabilityMeasure (law r) :=
  isProbabilityMeasure_withDensity_of_mass (fun x => (hr.pos x).le) hr.mass

theorem periodic_score (hr : State r g c G) (j) (m : Fin d → ℤ) :
    Function.Periodic (RelativeFlow.score r g j) (fun k => (m k : ℝ)) := by
  intro x
  rw [RelativeFlow.score,RelativeFlow.score,hr.periodic m,hr.periodic_grad j m]

/-- The density in the reference expectation removes the denominator
of the log gradient. -/
theorem weighted (hr : State r g c G) (a : Fin d) (f : Cell d → ℝ) :
    (∫ x, RelativeFlow.score r g a x * f x ∂law r) = ∫ x, g a x * f x ∂torusVolume d := by
  rw [law, integral_withDensity_eq_integral_toReal_smul hr.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hr.pos x).le,smul_eq_mul,RelativeFlow.score]
  field_simp [(hr.pos x).ne']

theorem transpose_mean (hr : State r g c G) (a : Fin d) {V : Cell d → ℝ}
    (hp : ∀ m : Fin d → ℤ, Function.Periodic V (fun k => (m k : ℝ))) (x : Cell d) :
    (∫ y, RelativeFlow.score r g a y * V (y-x) ∂law r) =
      ∫ y, V y * g a (x - -y) ∂torusVolume d := by
  rw [hr.weighted]
  let f := fun y => g a y * V (y-x)
  have hper (m : Fin d → ℤ) : Function.Periodic f (fun k => (m k : ℝ)) := by
    intro y
    dsimp only [f]
    rw [hr.periodic_grad a m,add_sub_right_comm, hp m]
  refine (integral_cell_shift hper x).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun y => by
    simp only [f,add_sub_cancel_left,sub_neg_eq_add,add_comm y x,mul_comm])

theorem forward_mean (hr : State r g c G) (j : Fin d) {V : Cell d → ℝ}
    (hp : ∀ m : Fin d → ℤ, Function.Periodic V (fun k => (m k : ℝ))) (x : Cell d) :
    (∫ y, RelativeFlow.score r g j y * V (x-y) ∂law r) =
      ∫ y, V y * g j (x-y) ∂torusVolume d := by
  rw [hr.weighted]
  let f := fun y => g j y * V (x-y)
  have hper (m : Fin d → ℤ) : Function.Periodic f (fun k => (m k : ℝ)) := by
    intro y
    dsimp only [f]
    rw [hr.periodic_grad j m,sub_add_eq_sub_sub, (hp m).sub_eq]
  refine (integral_cell_sub hper x).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [f,sub_sub_cancel,mul_comm])

variable [IsProbabilityMeasure μ]

theorem reverse_zero (hr : State r g c G) (hk : KernelSplit κ W U K)
    (h : ScoredLaw μ u e) (l : Fin N) :
    (∑ a, ∑ j, ∫ z, component u e l j z *
      (∫ y, RelativeFlow.score r g a y * W a j (y-z.2 l) ∂law r) ∂μ) = 0 := by
  simp_rw [fun a j x => hr.transpose_mean a (hk.matrix_per a j) x]
  exact (h.position l).convolution_double hk hr

end RelativeFlow.State
end JabinWang
