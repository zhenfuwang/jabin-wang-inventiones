import JabinWang.RightWords

/-!
# The exact count in JFA Lemma 5

Fix an alphabet A of old labels and the set s of positions using fresh
labels. A word on the old positions is unrestricted. On s we need an
effective word on the complementary alphabet. Both alphabets may be empty.
-/

namespace JabinWang.JFA

open Finset

variable {p N : ℕ} {I J : MultiIndex N p}

/-- Positions in the right word whose labels do not appear on the left. -/
def outside (A : Finset (Fin N)) (J : MultiIndex N p) : Finset (Fin p) :=
  univ.filter fun i => J i ∉ A

@[simp] theorem mem_outside {A : Finset (Fin N)} {i : Fin p} :
    i ∈ outside A J ↔ J i ∉ A := by simp [outside]

/-- The right word may contain a new label only if that label is repeated. -/
theorem right_iff (hI : I ∈ effective N p) :
    J ∈ rightWords I ↔ ∀ b ∉ univ.image I, multiplicity J b ≠ 1 := by
  rw [mem_rightWords, compatible_iff]
  simp only [mem_image_iff_multiplicity_pos, not_lt, Nat.le_zero]
  exact and_iff_right (fun b h => (mem_effective.mp hI b h).elim)

namespace SplitWord

variable (A : Finset (Fin N)) (s : Finset (Fin p))

abbrev Old := {i // i ∉ s} → ↥A
abbrev Fresh := MultiIndex (N - A.card) s.card

noncomputable def freshEquiv : {b // b ∉ A} ≃ Fin (N - A.card) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])

noncomputable def join (u : Old A s) (v : Fresh A s) : MultiIndex N p :=
  fun i => if h : i ∈ s then
    ((freshEquiv A).symm (v (s.equivFin ⟨i,h⟩))).val
  else (u ⟨i,h⟩).val

variable {A s}

theorem join_new (u : Old A s) (v : Fresh A s) (i : ↥s) :
    join A s u v i.val = ((freshEquiv A).symm (v (s.equivFin i))).val := by
  simp [join, i.property]

theorem join_old (u : Old A s) (v : Fresh A s) (i : {j // j ∉ s}) :
    join A s u v i.val = (u i).val := by
  simp [join, i.property]

theorem outside_join (u : Old A s) (v : Fresh A s) :
    outside A (join A s u v) = s := by
  ext i
  rw [mem_outside]
  by_cases hi : i ∈ s
  · rw [join_new u v ⟨i,hi⟩]
    exact iff_of_true ((freshEquiv A).symm (v (s.equivFin ⟨i,hi⟩))).property hi
  · rw [join_old u v ⟨i,hi⟩]
    exact iff_of_false (not_not.mpr (u ⟨i,hi⟩).property) hi

theorem join_injective {u u' : Old A s} {v v' : Fresh A s}
    (he : join A s u v = join A s u' v') : u = u' ∧ v = v' := by
  constructor
  · funext i
    apply Subtype.ext
    rw [← join_old u v i, ← join_old u' v' i, he]
  · funext i
    obtain ⟨j,rfl⟩ := s.equivFin.surjective i
    apply (freshEquiv A).symm.injective
    apply Subtype.ext
    rw [← join_new u v j, ← join_new u' v' j, he]

theorem join_surjective (he : outside A J = s) :
    ∃ (u : Old A s) (v : Fresh A s), join A s u v = J := by
  have h (i) : i ∈ s ↔ J i ∉ A := by rw [← he, mem_outside]
  let u : Old A s := fun i => ⟨J i.val, not_not.mp (mt (h i.val).mpr i.property)⟩
  let v : Fresh A s := fun i =>
    let j := s.equivFin.symm i
    freshEquiv A ⟨J j.val, (h j.val).mp j.property⟩
  refine ⟨u,v, funext fun i => ?_⟩
  by_cases hi : i ∈ s
  · rw [join_new u v ⟨i,hi⟩]
    simp [v]
  · exact join_old u v ⟨i,hi⟩

theorem join_multiplicity (u : Old A s) (v : Fresh A s) (b : {b // b ∉ A}) :
    multiplicity (join A s u v) b.val = multiplicity v (freshEquiv A b) := by
  have hs (i) (hi : i ∈ univ.filter fun i => join A s u v i = b.val) : i ∈ s := by
    rw [← outside_join u v, mem_outside, (mem_filter.mp hi).2]
    exact b.property
  have he (i : ↥s) : join A s u v i.val = b.val ↔ v (s.equivFin i) = freshEquiv A b := by
    rw [join_new, ← Subtype.ext_iff, Equiv.symm_apply_eq]
  unfold multiplicity
  refine card_bij (fun i hi => s.equivFin ⟨i, hs i hi⟩) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (he ⟨i,hs i hi⟩).mp (mem_filter.mp hi).2⟩
  · intro i hi k hk h
    exact congrArg Subtype.val (s.equivFin.injective h)
  · intro i hi
    obtain ⟨j,rfl⟩ := s.equivFin.surjective i
    exact ⟨j.val, mem_filter.mpr ⟨mem_univ _, (he j).mpr (mem_filter.mp hi).2⟩, rfl⟩

end SplitWord

open SplitWord

theorem right_fiber_card (hI : I ∈ effective N p) (s : Finset (Fin p)) :
    let A := univ.image I
    ((rightWords I).filter fun J => outside A J = s).card =
      A.card ^ (p - s.card) * (effective (N - A.card) s.card).card := by
  intro A
  have hu : (univ : Finset (Old A s)).card = A.card ^ (p - s.card) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe]
  rw [← hu, ← card_product]
  symm
  refine card_bij (fun q _ => join A s q.1 q.2) ?_ ?_ ?_
  · rintro ⟨u,v⟩ hv
    refine mem_filter.mpr ⟨(right_iff hI).mpr ?_, outside_join u v⟩
    intro b hb
    rw [join_multiplicity u v ⟨b,hb⟩]
    exact mem_effective.mp (mem_product.mp hv).2 _
  · rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ h
    exact Prod.ext (join_injective h).1 (join_injective h).2
  · intro J hJ
    obtain ⟨hr,he⟩ := mem_filter.mp hJ
    obtain ⟨u,v,rfl⟩ := join_surjective he
    refine ⟨(u,v), mem_product.mpr ⟨mem_univ _, mem_effective.mpr ?_⟩, rfl⟩
    intro j
    obtain ⟨b,rfl⟩ := (freshEquiv A).surjective j
    rw [← join_multiplicity u v b]
    exact (right_iff hI).mp hr _ b.property

/-- The all-orders form of the exact formula in Lemma 5. The empty
fresh word contributes one. No effective word has length one. -/
theorem right_count (hI : I ∈ effective N p) :
    let l := (univ.image I).card
    (rightWords I).card = ∑ j ∈ range (p+1),
      p.choose j * (l ^ (p-j) * (effective (N-l) j).card) := by
  intro l
  let f (j : ℕ) := l ^ (p-j) * (effective (N-l) j).card
  rw [card_eq_sum_card_fiberwise (f := outside (univ.image I))
    (t := (univ : Finset (Fin p)).powerset)
    (fun J _ => mem_powerset.mpr (subset_univ (outside (univ.image I) J)))]
  simp_rw [right_fiber_card hI]
  rw [sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun j _ => ?_
  simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
    sum_powersetCard j (univ : Finset (Fin p)) f

end JabinWang.JFA
