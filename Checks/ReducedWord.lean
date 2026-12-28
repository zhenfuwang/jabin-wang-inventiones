import JabinWang.OrbitExpansion

/-!
# Ties in Definition 3, including the range of Proposition 5
-/

namespace JabinWang

namespace Checks.Reduced

open Finset

def left : MultiIndex 4 2 := fun i => ⟨i.val,by omega⟩

def flip : Equiv.Perm (Fin 4) := Equiv.swap 0 1

theorem left_reduced : JabinWang.Reduced left := by
  exact (reduced_iff left).mpr (by decide)

/-- At k = 1 and N = 4 the two words (0,1) and (1,0) are distinct
reduced words in one orbit. Their multiplicity vector is (1,1,0,0). -/
theorem nonunique :
    4 * 1 ≤ 4 ∧ JabinWang.Reduced left ∧ JabinWang.Reduced (flip ∘ left) ∧
      flip ∘ left ≠ left ∧ multiplicity (flip ∘ left) = multiplicity left := by
  have hr := (left_reduced.permute_iff flip).mpr (by decide)
  refine ⟨by decide, left_reduced,hr,?_,?_⟩
  · intro h
    have h₀ := congrFun h 0
    exact absurd h₀ (by decide)
  exact JabinWang.Reduced.unique_signature (τ := Equiv.refl _) hr left_reduced

theorem tie_resolved : canonicalWord (flip ∘ left) = left := by
  rw [canonicalWord_permute]
  exact Canonical.canonicalWord_eq ((canonical_iff left).mpr ⟨left_reduced, by decide⟩)

theorem exactly_two : rightBlock 4 2 2 0 = {left,flip ∘ left} := by
  ext J
  simp only [mem_insert,mem_singleton]
  have he : ∀ I : MultiIndex 4 2,
      I ∈ rightBlock 4 2 2 0 ↔ I = left ∨ I = flip ∘ left := by decide
  exact he J

/-- Both fibers are counted even though there are only two representatives. -/
theorem fiber_sizes :
    (univ.filter fun J : MultiIndex 4 2 => canonicalWord J = canonicalWord left).card = 12 ∧
    (univ.filter fun J : MultiIndex 4 2 =>
      canonicalWord J = canonicalWord (fun _ => 0)).card = 4 ∧
    12 + 4 = Fintype.card (MultiIndex 4 2) := by
  rw [card_canonical_fiber,card_canonical_fiber,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin]
  decide

theorem empty (N : ℕ) (I : MultiIndex N 0) :
    JabinWang.Reduced I ∧ canonicalWord I = I ∧ (rightWords I).card = 1 := by
  have hi : ∀ b, multiplicity I b = 0 := by simp [multiplicity]
  refine ⟨fun a b _ => by simp [wordKey,hi],Subsingleton.elim _ _,?_⟩
  have he : rightWords I = {I} := by
    ext J
    have h : J = I := Subsingleton.elim _ _
    rw [h,mem_rightWords,mem_singleton]
    simp [Compatible,hi]
  simp [he]

end Checks.Reduced

end JabinWang
