import JabinWang.CyclicCover

/-!
# Collections of ordered marginals with equal label multiplicities
-/

namespace JabinWang
open MeasureTheory Function Finset
open scoped ENNReal

variable {X ι : Type*} [Fintype ι] {N k m : ℕ}
  {A : ι → Fin k ↪ Fin N}

/-- The set of samples observing particle i. No repeats are allowed
inside a sample, but the samples themselves can overlap or coincide. -/
def observing (A : ι → Fin k ↪ Fin N) (i : Fin N) : Finset ι :=
  univ.filter fun a => i ∈ univ.image (A a)

theorem mem_observing {a : ι} {i : Fin N} :
    a ∈ observing A i ↔ ∃ j, A a j = i := by simp [observing]

def LabelCover (A : ι → Fin k ↪ Fin N) (m : ℕ) : Prop :=
  ∀ i, (observing A i).card = m

theorem LabelCover.count (h : LabelCover A m) : Fintype.card ι * k = N * m := by
  have ht (a : ι) : ∑ i : Fin N, (if i ∈ univ.image (A a) then 1 else 0 : ℕ) = k := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [card_image_of_injective _ (A a).injective]
  have hu (i : Fin N) :
      ∑ a, (if i ∈ univ.image (A a) then 1 else 0 : ℕ) = m := by
    rw [← sum_filter]
    simpa [observing] using h i
  have he := sum_comm (s := univ) (t := univ)
    (f := fun a i => if i ∈ univ.image (A a) then 1 else (0 : ℕ))
  simpa only [ht,hu,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using he

theorem observing_update {i : Fin N} {a : ι} (ha : a ∉ observing A i) (x : Fin N → X) (y : X) :
    update x i y ∘ (A a) = x ∘ (A a) := by
  ext j
  exact update_of_ne (fun he => ha (mem_observing.mpr ⟨j,he⟩)) _ _

theorem labelCover_shifts [NeZero N] (a : Fin k ↪ Fin N) :
    LabelCover (shiftLabels a) k := by
  intro i
  have he : observing (shiftLabels a) i = coveringShifts a i := by
    ext l
    rw [mem_observing,coveringShifts,mem_image]
    simp only [mem_univ,true_and,sub_eq_iff_eq_add]
    exact exists_congr fun j => (eq_comm : l + a j = i ↔ i = l + a j)
  rw [he,coveringShifts_card]

end JabinWang
