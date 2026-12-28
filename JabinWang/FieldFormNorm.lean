import JabinWang.FieldApproximation
import JabinWang.FormSums

/-!
# Equivalence of norm and coordinate approximation
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace ContDiff
noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}
  {V : Fin d → Cell d → ℝ} {φ : Cell d → ℝ}

theorem FieldApproximation.approximable {G : ℕ → Cell d → E}
    (h : FieldApproximation F f e G) (hF : BoundedDivergence F f e) :
    FieldApproximable F e :=
  fun j => (h.convergence j).approximable (fun n => h.bounded n j)
    (hF.measurable.inner (stronglyMeasurable_const (b := e j))).measurable
    (hF.component_periodic j)

/-- The condition can be checked using the scalar speed. -/
theorem FieldApproximable.of_norm (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (h : FormApproximable (fun x => ‖F x‖)) : FieldApproximable F e := by
  intro j
  refine h.mono (hF.measurable.inner (stronglyMeasurable_const (b := e j))).measurable
    (hF.component_periodic j) (ae_of_all _ fun x => ?_)
  simpa [fieldComponent,he.norm_eq_one j] using abs_real_inner_le_norm (F x) (e j)

theorem FieldApproximable.norm (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e) (h : FieldApproximable F e) :
    FormApproximable (fun x => ‖F x‖) := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hm (j) : Measurable (fieldComponent F e j) :=
    (hF.measurable.inner (stronglyMeasurable_const (b := e j))).measurable
  have hs := FormApproximable.sum univ (u := fun j x => |fieldComponent F e j x|)
    (fun j _ => (h j).mono (hm j).abs (fun a x => congrArg abs (hF.component_periodic j a x))
      (ae_of_all _ fun _ => (abs_abs _).le))
  refine hs.mono hF.measurable.norm.measurable
    (fun a x => congrArg (fun y : E => ‖y‖) (hF.periodic a x)) (ae_of_all _ fun x => ?_)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (hn (F x)).trans (le_abs_self _)

theorem fieldApproximable_iff (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e) :
    FieldApproximable F e ↔ FormApproximable (fun x => ‖F x‖) :=
  ⟨FieldApproximable.norm e hF,FieldApproximable.of_norm e.orthonormal hF⟩

theorem fieldApproximation_iff (hd : 1 < d) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) :
    (∃ G, FieldApproximation F f e G) ↔ FieldApproximable F e :=
  ⟨fun ⟨_,h⟩ => h.approximable hF,fun h => h.approximation hd he hF⟩

end

end JabinWang
