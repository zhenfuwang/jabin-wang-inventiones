import JabinWang.VelocityRow

/-!
# The signed interaction in first derivatives only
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

namespace FirstOrder

variable [IsProbabilityMeasure μ]

namespace ScoredLaw

theorem relative_vector (h : ScoredLaw μ u e) (hk : KernelSplit κ W U K)
    (hr : RelativeFlow.State r g c G) (i : Fin N) (a : Fin d) :
    (∫ z, (component u e i a z - RelativeFlow.score r g a (z.2 i)) *
      fluct r (fun x y => U a (x-y)) i z ∂μ) =
      (∫ z, component u e i a z * fluct r (fun x y => U a (x-y)) i z ∂μ) -
      (∫ z, RelativeFlow.score r g a (z.2 i) * fluct r (fun x y => U a (x-y)) i z ∂μ) := by
  haveI := hr.probability
  have hi {f : ℝ × (Fin N → Cell d) → ℝ} (hf : Integrable f μ) :=
    (weighted_centered_row (law r) hf (V := fun x y => U a (x-y))
      ((hk.vector_meas a).comp (measurable_fst.sub measurable_snd))
      (fun _ _ => hk.vector_bound _ _) i).1
  simp only [sub_mul]
  exact integral_sub (hi ((h.position i).integrable a))
    (hi ((h.observed_top (hr.score_obs a).measurable (hr.score_bound a) i).integrable le_top))

/-- No separate convergence of Hessians is needed. The distribution
actions on the left determine the value for every admissible split. -/
theorem transfer (h : ScoredLaw μ u e) (hk : KernelSplit κ W U K)
    (hr : RelativeFlow.State r g c G) :
    signedInteraction μ κ r g =
      -(((∑ l, ∑ a, ∑ j, ∫ z, component u e l j z *
          fluct r (reverseEntry r g W a j) l z ∂μ) -
        ∑ i : Fin N, ∑ a, ∑ j, ∫ z, columnEntry r g W a j (z.2 i) ∂μ) / N) +
      (∑ i, ∑ a, ∫ z, (component u e i a z - RelativeFlow.score r g a (z.2 i)) *
        fluct r (fun x y => U a (x-y)) i z ∂μ) / N := by
  rw [signedInteraction,h.velocity_difference hk hr,h.divergence_difference hk hr]
  simp only [h.relative_vector hk hr, Finset.sum_sub_distrib]
  ring

end ScoredLaw

end FirstOrder
end JabinWang
