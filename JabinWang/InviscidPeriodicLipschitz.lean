import JabinWang.InviscidHessian
import JabinWang.InviscidSelected
import JabinWang.CoordinateTrace
import JabinWang.TorusSlope

/-!
# Checking the reference assumptions for periodic Lipschitz functions

On a cell, a C¹ function with Lipschitz partial derivatives has a
bounded weak Hessian. This supplies a convenient sufficient criterion
for the moment assumption without taking classical second derivatives.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set FirstOrder
open scoped NNReal

variable {d : ℕ} {u v : Cell d → ℝ} {C : ℝ≥0}

def CellLipschitz (u : Cell d → ℝ) : Prop :=
  (∀ b : Fin d → ℤ, Function.Periodic u (fun j => (b j : ℝ))) ∧
    ∃ C, LipschitzWith C u

theorem periodic_bound (h : Continuous u)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic u (fun j => (b j : ℝ))) :
    ∃ B : ℝ, ∀ x, ‖u x‖ ≤ B := by
  have ht : SpacePeriodic (fun z : ℝ × Cell d => u z.2) := fun b z => hp b z.2
  obtain ⟨B,hB⟩ := ht.boundedOn (h.comp continuous_snd) 0
  exact ⟨B, fun x => hB (0,x) ⟨le_rfl,le_rfl⟩⟩

namespace CellLipschitz

theorem of_c1 (h : ContDiff ℝ 1 u)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic u (fun j => (b j : ℝ))) :
    CellLipschitz u := by
  have hv : ∀ b : Fin d → ℤ,
      Function.Periodic (fun x => ‖fderiv ℝ u x‖) (fun j => (b j : ℝ)) := by
    intro b x
    dsimp only
    rw [← fderiv_comp_add_right, show (fun y => u (y + fun l => (b l : ℝ))) = u from funext (hp b)]
  obtain ⟨B,hb⟩ := periodic_bound (h.continuous_fderiv le_rfl).norm hv
  refine ⟨hp, Real.toNNReal B, lipschitzWith_of_nnnorm_fderiv_le (h.differentiable le_rfl) ?_⟩
  intro x
  exact NNReal.coe_le_coe.mp (((le_abs_self _).trans (hb x)).trans (Real.le_coe_toNNReal _))

theorem bounded (h : CellLipschitz u) : ∃ B : ℝ, ∀ x, ‖u x‖ ≤ B :=
  periodic_bound (Classical.choose_spec h.2).continuous h.1

theorem abs (h : CellLipschitz u) : CellLipschitz (fun x => |u x|) := by
  obtain ⟨hp,C,hC⟩ := h
  exact ⟨fun b x => congrArg (|·|) (hp b x), _, lipschitzWith_one_norm.comp hC⟩

theorem mul (h : CellLipschitz u) (g : CellLipschitz v) :
    CellLipschitz (fun x => u x * v x) := by
  obtain ⟨B,hb⟩ := h.bounded
  obtain ⟨D,hd⟩ := g.bounded
  obtain ⟨hp,K,hK⟩ := h
  obtain ⟨hq,L,hL⟩ := g
  have hB := (norm_nonneg _).trans (hb 0)
  have hD := (norm_nonneg _).trans (hd 0)
  refine ⟨fun b x => congrArg₂ (· * ·) (hp b x) (hq b x),
    ⟨B * L + K * D, by positivity⟩, lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  intro x y
  have he := lipschitzWith_iff_norm_sub_le.mp hK x y
  have hf := lipschitzWith_iff_norm_sub_le.mp hL x y
  change ‖u x * v x - u y * v y‖ ≤ (B * L + K * D) * ‖x - y‖
  rw [show u x * v x - u y * v y = u x * (v x - v y) + (u x - u y) * v y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul (hb x) hf (norm_nonneg _) hB)
    (mul_le_mul he (hd y) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem w11 (h : CellLipschitz u) : TorusW11 u (fun j => cellPartial j u) := by
  obtain ⟨B,hb⟩ := h.bounded
  obtain ⟨hp,C,hC⟩ := h
  exact ⟨hp, (integrable_const B).mono' hC.continuous.aestronglyMeasurable (ae_of_all _ hb),
    cellPartial_periodic hp, fun j => (integrable_const (C : ℝ)).mono'
      (measurable_fderiv_apply_const ℝ u (Pi.single j 1)).aestronglyMeasurable
      (ae_of_all _ (lipschitz_partial_bound hC j)), lipschitz_torus_partial hC hp⟩

theorem slice (h : CellLipschitz u) : ∃ B : ℝ, 0 ≤ B ∧ W1Slice u B B := by
  obtain ⟨B,hb⟩ := h.bounded
  obtain ⟨C,hC⟩ := h.2
  exact ⟨max B C, le_sup_of_le_right C.coe_nonneg, ae_of_all _ fun x =>
    (hb x).trans (le_max_left _ _), _, h.w11, fun j => ae_of_all _ fun x =>
      (lipschitz_partial_bound hC j x).trans (le_max_right _ _)⟩

theorem hessian (h : CellLipschitz (fun x => Real.log (v x)))
    (hs : ∀ j, CellLipschitz (cellPartial j (fun x => Real.log (v x))))
    (h0 : ∀ x, 0 ≤ v x) (hm : (∫ x, v x ∂torusVolume d) = 1) :
    ∃ M, 0 ≤ M ∧ LogHessianSlice v M := by
  let s := fun j => cellPartial j (fun x => Real.log (v x))
  let H := fun j i => cellPartial i (s j)
  choose C hc using fun j => (hs j).2
  let M : ℝ := ∑ j, ∑ _ : Fin d, (C j : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  letI : IsProbabilityMeasure (law v) :=
    lawOfDensity_probability (ae_of_all _ h0) hm
  refine ⟨M, hM, s, H, h.w11, fun j => (hs j).w11, LpGrowth.of_bound ?_ hM ?_⟩
  · exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun i _ =>
      (measurable_fderiv_apply_const ℝ (s j) (Pi.single i 1)).abs
  intro x
  rw [abs_of_nonneg (show 0 ≤ hessSize H x by unfold hessSize; positivity)]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => lipschitz_partial_bound (hc j) i x

end CellLipschitz
end JabinWang.Inviscid
