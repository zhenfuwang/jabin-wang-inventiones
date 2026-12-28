import JabinWang.MultiplierAction
import JabinWang.RegularizedField

/-!
# External field hypotheses for constructing particle solutions
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {e : Fin d → E} {f : Cell d → ℝ}

/-- Control only the components used by the weak equation. -/
def FieldMultiplier (F : Cell d → E) (e : Fin d → E) : Prop :=
  ∀ j, TorusMultiplier (fieldComponent F e j)

theorem FieldMultiplier.of_top (e : Fin d → E) (h : MemLp F ∞ (torusVolume d)) :
    FieldMultiplier F e :=
  fun j => TorusMultiplier.of_top (h.inner_const (𝕜 := ℝ) (e j))

theorem FieldMultiplier.of_components (h : BoundedDivergence F f e)
    (ha : ∀ j, AbsolutePotential (fieldComponent F e j)) :
    FieldMultiplier F e :=
  fun j => (ha j).multiplier (h.component_integrable j)

theorem FieldMultiplier.of_norm (he : Orthonormal ℝ e) (h : StronglyMeasurable F)
    (hn : TorusMultiplier (fun x => ‖F x‖)) : FieldMultiplier F e := by
  intro j
  refine hn.mono (h.inner (stronglyMeasurable_const (b := e j))).aestronglyMeasurable ?_
  filter_upwards with x
  simpa [fieldComponent,he.norm_eq_one j] using abs_real_inner_le_norm (F x) (e j)

theorem BoundedDivergence.norm_integrable (e : OrthonormalBasis (Fin d) ℝ E)
    (h : BoundedDivergence F f e) : Integrable (fun x => ‖F x‖) (torusVolume d) :=
  h.distributional.tests.integrable_norm measurable_id h.measurable
    (norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
      simpa only [real_inner_comm v] using (e.sum_repr' v).symm))

theorem FieldMultiplier.of_absolute (e : OrthonormalBasis (Fin d) ℝ E)
    (h : BoundedDivergence F f e) (ha : AbsolutePotential (fun x => ‖F x‖)) :
    FieldMultiplier F e :=
  of_norm e.orthonormal h.measurable (ha.multiplier (h.norm_integrable e))

theorem TorusMultiplier.sum {ι : Type*} (I : Finset ι) {u : ι → Cell d → ℝ}
    (h : ∀ i ∈ I, TorusMultiplier (u i)) : TorusMultiplier (fun x => ∑ i ∈ I, u i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact TorusMultiplier.of_top MemLp.zero
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem FieldMultiplier.norm (e : OrthonormalBasis (Fin d) ℝ E) (h : FieldMultiplier F e)
    (hm : StronglyMeasurable F) : TorusMultiplier (fun x => ‖F x‖) := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hs := TorusMultiplier.sum Finset.univ (u := fun j x => |fieldComponent F e j x|)
    (fun j _ => (h j).absolute)
  refine hs.mono hm.norm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (hn (F x)).trans (le_abs_self _)

/-- With a basis and a distributional divergence, the full hypothesis
is equivalent to a single absolute divergence potential for the speed. -/
theorem fieldMultiplier_iff (e : OrthonormalBasis (Fin d) ℝ E)
    (h : BoundedDivergence F f e) :
    FieldMultiplier F e ↔ AbsolutePotential (fun x => ‖F x‖) :=
  ⟨fun hf => (hf.norm e h.measurable).absolutePotential, FieldMultiplier.of_absolute e h⟩

end JabinWang
