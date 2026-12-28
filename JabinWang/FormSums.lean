import JabinWang.FormTails

/-!
# Finite sums of potentials with vanishing form tails
-/

namespace JabinWang

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {k g f φ : Cell d → ℝ} {p r A B C ε : ℝ}

theorem FormApproximable.zero : FormApproximable (fun _ : Cell d => (0:ℝ)) := by
  intro ε hε
  refine ⟨_,measurable_const (a := (0:ℝ)),fun _ _ => rfl,⟨0,fun x => by simp⟩,?_⟩
  simp only [sub_self]
  exact FormBound.of_bound aestronglyMeasurable_const hε.le
    (ae_of_all _ fun _ => (abs_zero.trans_le hε.le))

theorem FormApproximable.neg (h : FormApproximable k) : FormApproximable (fun x => -k x) := by
  intro ε hε
  obtain ⟨u,hm,hp,⟨M,hM⟩,hu⟩ := h ε hε
  refine ⟨fun x => -u x,hm.neg,fun a x => congrArg Neg.neg (hp a x),
    ⟨M,fun x => (norm_neg _).trans_le (hM x)⟩,?_⟩
  simpa only [neg_sub_neg] using hu.swap

theorem FormApproximable.add (h : FormApproximable k) (h' : FormApproximable g) :
    FormApproximable (fun x => k x + g x) := by
  simpa only [sub_neg_eq_add] using h.sub h'.neg

theorem FormApproximable.sum {ι : Type*} (I : Finset ι) {u : ι → Cell d → ℝ}
    (h : ∀ i ∈ I, FormApproximable (u i)) :
    FormApproximable (fun x => ∑ i ∈ I, u i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end JabinWang
