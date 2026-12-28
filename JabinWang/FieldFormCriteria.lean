import JabinWang.FormUniformSmall
import JabinWang.UniformFormApproximation

/-!
# Two precise criteria for divergence-preserving approximation
-/

namespace JabinWang

open MeasureTheory Set Filter Real Finset EnergyTest
open scoped ENNReal Topology ContDiff

noncomputable section

variable {d : ℕ} {φ k g : Cell d → ℝ} {a b A B C ε δ : ℝ}

theorem FormMultiplier.mono (h : FormMultiplier k) (hm : Measurable g)
    (he : ∀ᵐ x ∂torusVolume d, |g x| ≤ |k x|) : FormMultiplier g :=
  ⟨_,h.choose_spec.mono hm.aestronglyMeasurable he⟩

theorem FormMultiplier.add (h : FormMultiplier k) (h' : FormMultiplier g) :
    FormMultiplier (fun x => k x + g x) :=
  ⟨_,h.choose_spec.add h'.choose_spec⟩

theorem FormMultiplier.sum {ι : Type*} (I : Finset ι) {u : ι → Cell d → ℝ}
    (h : ∀ i ∈ I, FormMultiplier (u i)) :
    FormMultiplier (fun x => ∑ i ∈ I, u i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact FormApproximable.zero.multiplier
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {G : ℕ → Cell d → E}

theorem formMultiplier_norm_iff (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e) :
    FormMultiplier (fun x => ‖F x‖) ↔ ∀ j, FormMultiplier (fieldComponent F e j) := by
  constructor
  · intro h j
    refine h.mono (hF.measurable.inner (stronglyMeasurable_const (b := e j))).measurable
      (ae_of_all _ fun x => ?_)
    simpa [fieldComponent,e.orthonormal.norm_eq_one j] using abs_real_inner_le_norm (F x) (e j)
  intro h
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hs := FormMultiplier.sum univ (u := fun j x => |fieldComponent F e j x|)
    (fun j _ => ⟨_,(h j).choose_spec.absolute⟩)
  refine hs.mono hF.measurable.norm.measurable (ae_of_all _ fun x => ?_)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (hn (F x)).trans (le_abs_self _)

theorem UniformFormApproximation.form (e : OrthonormalBasis (Fin d) ℝ E)
    (h : UniformFormApproximation F f e G) (hF : BoundedDivergence F f e) :
    FormMultiplier (fun x => ‖F x‖) := by
  refine (formMultiplier_norm_iff e hF).mpr fun j => ?_
  obtain ⟨C,_,ha,_⟩ := h.estimate j
  have h₀ := (TorusMultiplier.of_top (h.bounded 0 j)).formMultiplier
  exact ⟨_,by simpa only [sub_add_cancel] using (ha 0).swap.add h₀.choose_spec⟩

theorem uniformFormApproximation_iff (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e) :
    (∃ G, UniformFormApproximation F f e G) ↔ FormMultiplier (fun x => ‖F x‖) :=
  ⟨fun ⟨_,h⟩ => h.form e hF,hF.uniform_approximation e.orthonormal⟩

theorem fieldApproximation_iff_infinitesimal (hd : 1 < d)
    (e : OrthonormalBasis (Fin d) ℝ E) (hF : BoundedDivergence F f e) :
    (∃ G, FieldApproximation F f e G) ↔ InfinitesimalForm (fun x => ‖F x‖) :=
  (fieldApproximation_iff hd e.orthonormal hF).trans
    ((fieldApproximable_iff e hF).trans (formApproximable_iff_infinitesimal
      hF.measurable.norm.measurable (fun b x => congrArg norm (hF.periodic b x))))

end

end JabinWang
