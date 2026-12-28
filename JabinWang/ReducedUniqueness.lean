import JabinWang.CanonicalWord

/-!
# The exact ambiguity in Definition 3
-/

namespace JabinWang

open Finset
variable {N p : ℕ} {I J : MultiIndex N p} {b c : Fin N}

/-- A reduced word is unique in its relabeling class precisely when
no two used labels have equal multiplicity. -/
theorem Reduced.unique_iff (h : Reduced I) :
    (∀ σ : Equiv.Perm (Fin N), Reduced (σ ∘ I) → σ ∘ I = I) ↔
      ∀ b c, 0 < multiplicity I b → multiplicity I b = multiplicity I c → b = c := by
  constructor
  · intro hu b c hb hbc
    have hr : Reduced (Equiv.swap b c ∘ I) := by
      refine (h.permute_iff _).mpr fun a => ?_
      by_cases hab : a = b
      · rw [hab,Equiv.swap_apply_left,hbc]
      by_cases hac : a = c
      · rw [hac,Equiv.swap_apply_right,hbc]
      rw [Equiv.swap_apply_of_ne_of_ne hab hac]
    obtain ⟨l,_,hl⟩ := mem_image.mp ((mem_image_iff_multiplicity_pos I b).mpr hb)
    have he := congrFun (hu _ hr) l
    rw [Function.comp_apply,hl,Equiv.swap_apply_left] at he
    exact he.symm
  intro hu σ hs
  funext l
  exact (hu (I l) (σ (I l))
    ((mem_image_iff_multiplicity_pos _ _).mp (mem_image_of_mem _ (mem_univ l)))
    (((h.permute_iff σ).mp hs (I l)).symm)).symm

theorem canonicalWord_permute (σ : Equiv.Perm (Fin N)) (I : MultiIndex N p) :
    canonicalWord (σ ∘ I) = canonicalWord I := by
  let τ := σ.trans (canonicalPermutation (σ ∘ I))
  exact Canonical.unique (I := I) (σ := τ) (τ := canonicalPermutation I)
    (canonicalWord_spec (σ ∘ I)) (canonicalWord_spec I)

theorem Canonical.canonicalWord_eq (h : Canonical I) : canonicalWord I = I :=
  Canonical.unique (I := I) (σ := canonicalPermutation I) (τ := Equiv.refl _)
    (canonicalWord_spec I) h

theorem canonicalWord_idempotent (I : MultiIndex N p) :
    canonicalWord (canonicalWord I) = canonicalWord I :=
  (canonicalWord_spec I).canonicalWord_eq

/-- The tie-breaking convention gives a complete invariant of label
permutations, without changing the order of positions. -/
theorem canonicalWord_eq_iff :
    canonicalWord I = canonicalWord J ↔ ∃ σ : Equiv.Perm (Fin N), I = σ ∘ J := by
  constructor
  · intro h
    refine ⟨(canonicalPermutation J).trans (canonicalPermutation I).symm,?_⟩
    funext l
    exact ((canonicalPermutation I).eq_symm_apply).mpr (congrFun h l)
  rintro ⟨σ,rfl⟩
  exact canonicalWord_permute σ J

end JabinWang
