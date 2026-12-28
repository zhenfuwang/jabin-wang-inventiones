import JabinWang.RemainderBound
import JabinWang.SectionEstimate
import JabinWang.WeightedRows

/-!
# Subtracting the score-weighted fluctuation of the bounded remainder
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}

namespace DiagonalDensity

theorem row_remainder (hl : DiagonalDensity κ L B)
    (hu : DiagonalPotential (kernelDiv κ) (fun _ => U) K) (hr : RelativeFlow.State r g c G)
    (x y : Cell d) :
    rowFluctuation (law r) (remainderPair L U r g) x y =
      ∑ j, RelativeFlow.score r g j x *
        (rowFluctuation (law r) (fun x y => L j (x-y)) x y -
         rowFluctuation (law r) (fun x y => U j (x-y)) x y) := by
  haveI := hr.probability
  have hi (j) : Integrable (fun y => L j (x-y)) (law r) :=
    Integrable.of_bound ((hl.density j).measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun _ => hl.entry _ _)
  have hv (j) : Integrable (fun y => U j (x-y)) (law r) :=
    Integrable.of_bound ((hu.measurable () j).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable K
        (ae_of_all _ fun _ => hu.entry () _ _)
  have hm (j) (_ : j ∈ univ) : Integrable
      (fun y => (L j (x-y) - U j (x-y)) * RelativeFlow.score r g j x) (law r) :=
    ((hi j).sub (hv j)).mul_const _
  simp only [rowFluctuation,remainderPair,Inviscid.pairField,Pi.zero_apply,add_zero]
  rw [integral_finset_sum _ hm,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_mul_const,integral_sub (hi j) (hv j)]
  ring

theorem mean_remainder (hl : DiagonalDensity κ L B)
    (hu : DiagonalPotential (kernelDiv κ) (fun _ => U) K) (hr : RelativeFlow.State r g c G)
    (x : Fin N → Cell d) :
    meanInteraction (rowFluctuation (law r) (remainderPair L U r g)) x =
      ∑ i, ∑ j, (RelativeFlow.score r g j (x i) * fluct r (fun x y => L j (x-y)) i (s,x) -
        RelativeFlow.score r g j (x i) * fluct r (fun x y => U j (x-y)) i (s,x)) := by
  simp only [meanInteraction,pairSum,hl.row_remainder hu hr,fluct,empiricalRowMean]
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,mul_div_assoc,sub_div,mul_sub]

end DiagonalDensity
end JabinWang
