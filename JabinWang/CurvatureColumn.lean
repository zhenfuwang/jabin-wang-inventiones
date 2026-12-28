import JabinWang.ScoreMatrixRow
import JabinWang.PeriodicColumn

/-!
# The second divergence against a translated Sobolev density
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
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

namespace DiagonalPotential

theorem double_action (hw : DiagonalPotential κ W K)
    (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B) (hψ : PeriodicTest ψ) :
    (∑ i, ∑ j, ∫ x, W i j x * cellPartial j (cellPartial i ψ) x ∂torusVolume d) =
      ∫ x, f x * ψ x ∂torusVolume d := by
  have he := (hd.density ()).action ψ hψ
  unfold kernelDiv at he
  simp_rw [fun i => hw.action i _ (hψ.partial i),Finset.sum_neg_distrib,neg_neg] at he
  exact he

theorem double_column (hw : DiagonalPotential κ W K)
    (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B)
    (hψ : PeriodicTest ψ) (y : Cell d) :
    (∑ k, ∫ x, translatedMatrix W k x y * cellHessian ψ k x ∂torusVolume d) =
      ∫ x, f (x-y) * ψ x ∂torusVolume d := by
  have hp (b : Fin d → ℤ) :
      Function.Periodic (fun x => f (x-y) * ψ x) (fun l => (b l : ℝ)) := by
    intro x
    simp only [add_sub_right_comm,(hd.density ()).periodic b (x-y),hψ.2 b x]
  rw [← integral_cell_shift hp y]
  simp only [add_sub_cancel_right]
  rw [← hw.double_action hd (hψ.shift y), ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let F := fun x => W i j (x-y) * cellPartial j (cellPartial i ψ) x
  have hp' (b : Fin d → ℤ) : Function.Periodic F (fun l => (b l : ℝ)) := by
    intro x
    unfold F
    rw [add_sub_right_comm,hw.periodic i j b,((hψ.partial i).partial j).2 b]
  simpa only [translatedMatrix,cellHessian,Equiv.symm_apply_apply,cellPartial_shift,
    F,add_sub_cancel_right] using (integral_cell_shift hp' y).symm

/-- Both sides converge in the same regularization. The bounded matrix
is paired with the weak Hessian and the divergence with the density. -/
theorem hessian_column (hw : DiagonalPotential κ W K)
    (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B)
    (hr : SpatialSobolev r D M) (y : Cell d) :
    (∫ x, ∑ k, translatedMatrix W k x y * D.hess k x ∂torusVolume d) =
      ∫ x, f (x-y) * r x ∂torusVolume d := by
  have hv (k) : MemLp (fun x => translatedMatrix W k x y) ∞ (torusVolume d) :=
    memLp_top_of_bound (translatedMatrix_measurable hw.measurable k).of_uncurry_right.aestronglyMeasurable
      K (ae_of_all _ fun x => translatedMatrix_bound hw.entry k x y)
  have hf : MemLp (fun x => f (x-y)) ∞ (torusVolume d) :=
    memLp_top_of_bound ((hd.density ()).measurable.comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable B (ae_of_all _ fun _ => hd.entry () _)
  have ha (k) := (hr.approximation.2 k).smul_of_bounded (hv k)
  have hi (k) (_ : k ∈ univ) :
      Integrable (fun x => translatedMatrix W k x y * D.hess k x) (torusVolume d) :=
    memLp_one_iff_integrable.mp (ha k).limit
  rw [integral_finset_sum univ hi]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finset_sum univ fun k _ => (ha k).integral)
    ((smoothSeq_torus_L1 hr.density.local).smul_of_bounded hf).integral
    (Eventually.of_forall fun n => hw.double_column hd (hr.approximation.1 n) y)

end DiagonalPotential
end JabinWang
