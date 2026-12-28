import JabinWang.SignedInteraction

/-!
# Recentering the reversed matrix without a Hessian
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

noncomputable def reverseEntry (r : Cell d → ℝ) (g : Fin d → Cell d → ℝ)
    (W : Fin d → Fin d → Cell d → ℝ) (a j : Fin d) (x y : Cell d) :=
  RelativeFlow.score r g a y * W a j (y-x)

noncomputable def columnEntry (r : Cell d → ℝ) (g : Fin d → Cell d → ℝ)
    (W : Fin d → Fin d → Cell d → ℝ) (a j : Fin d) (x : Cell d) :=
  ∫ y, RelativeFlow.score r g j y * reverseEntry r g W a j y x ∂law r

theorem reverse_entry_bound (hk : KernelSplit κ W U K) (hr : RelativeFlow.State r g c G)
    (a j : Fin d) :
    Measurable (Function.uncurry (reverseEntry r g W a j)) ∧
      ∀ x y, |reverseEntry r g W a j x y| ≤ G / c * K := by
  refine ⟨((hr.score_obs a).measurable.comp measurable_snd).mul
    ((hk.matrix_meas a j).comp (measurable_snd.sub measurable_fst)),fun x y => ?_⟩
  rw [reverseEntry,abs_mul]
  exact mul_le_mul (hr.score_bound a y) (hk.matrix_bound a j _) (abs_nonneg _)
    (div_nonneg hr.nonneg hr.positive.le)

theorem column_entry_eq (hk : KernelSplit κ W U K) (hr : RelativeFlow.State r g c G)
    (a j : Fin d) (x : Cell d) :
    columnEntry r g W a j x =
      RelativeFlow.score r g a x * (∫ y, W a j y * g j (x-y) ∂torusVolume d) := by
  rw [← hr.forward_mean j (hk.matrix_per a j)]
  simp only [columnEntry,reverseEntry, mul_left_comm _ (RelativeFlow.score r g a x),
    integral_const_mul]

theorem ScoredLaw.reverse_row (h : ScoredLaw μ u e) (hk : KernelSplit κ W U K)
    (hr : RelativeFlow.State r g c G) (l : Fin N) :
    (∑ a, ∑ j, ∫ z, component u e l j z * fluct r (reverseEntry r g W a j) l z ∂μ) =
      ∑ a, ∑ j, (∑ i, ∫ z, (component u e l j z * RelativeFlow.score r g a (z.2 i)) *
        W a j (z.2 i - z.2 l) ∂μ) / N := by
  haveI := hr.probability
  have he (a j) := reverse_entry_bound hk hr a j
  have hw (a j) := (weighted_centered_row (law r) ((h.position l).integrable j)
    (he a j).1 (he a j).2 l).2
  have hx (a j) := (weighted_row ((h.position l).integrable j) (he a j).1 (he a j).2 l).2
  simp only [fluct,hw,hx,Finset.sum_sub_distrib,reverseEntry,hr.reverse_zero hk h l,
    sub_zero,mul_assoc]

/-- Interchange the ordered particle indices only in the matrix term. -/
theorem ScoredLaw.reverse_sum (h : ScoredLaw μ u e) (hk : KernelSplit κ W U K)
    (hr : RelativeFlow.State r g c G) :
    (∑ l, ∑ a, ∑ j, ∫ z, component u e l j z * fluct r (reverseEntry r g W a j) l z ∂μ) =
      ∑ i, ∑ a, (∑ l, ∑ j, ∫ z, (component u e l j z * RelativeFlow.score r g a (z.2 i)) *
        W a j (z.2 i - z.2 l) ∂μ) / N := by
  simp_rw [h.reverse_row hk hr, ← Finset.sum_div]
  refine congrArg (· / (N:ℝ)) ?_
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i a =>
    ∑ l, ∑ j, ∫ z, (component u e l j z * RelativeFlow.score r g a (z.2 i)) *
        W a j (z.2 i - z.2 l) ∂μ)]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (f := fun i l =>
    ∑ j, ∫ z, (component u e l j z * RelativeFlow.score r g a (z.2 i)) *
        W a j (z.2 i - z.2 l) ∂μ)]
  exact sum_congr rfl fun l _ => Finset.sum_comm

end FirstOrder
end JabinWang
