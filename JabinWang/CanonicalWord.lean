import JabinWang.ReducedSignature

/-!
# Breaking multiplicity ties by first occurrence
-/

namespace JabinWang

open Finset
variable {N p : ℕ} {I J : MultiIndex N p} {b c : Fin N}

/-- The sentinel p is used precisely for a label absent from the word. -/
def firstOccurrence (I : MultiIndex N p) (b : Fin N) : ℕ :=
  let s := univ.filter fun i => I i = b
  if h : s.Nonempty then (s.min' h).val else p

theorem firstOccurrence_permute (σ : Equiv.Perm (Fin N)) (I : MultiIndex N p) (b : Fin N) :
    firstOccurrence (σ ∘ I) b = firstOccurrence I (σ.symm b) := by
  simp only [firstOccurrence,Function.comp_apply,σ.apply_eq_iff_eq_symm_apply]

theorem firstOccurrence_spec (h : 0 < multiplicity I b) :
    ∃ i : Fin p, i.val = firstOccurrence I b ∧ I i = b ∧ ∀ j, I j = b → i ≤ j := by
  let s := univ.filter fun i => I i = b
  have hs : s.Nonempty := card_pos.mp h
  refine ⟨s.min' hs,?_,(mem_filter.mp (min'_mem s hs)).2,fun j hj => ?_⟩
  · simp only [firstOccurrence, dif_pos hs, s]
  exact min'_le _ _ (mem_filter.mpr ⟨mem_univ j,hj⟩)

theorem firstOccurrence_injective (hb : 0 < multiplicity I b)
    (hc : 0 < multiplicity I c) (he : firstOccurrence I b = firstOccurrence I c) : b = c := by
  obtain ⟨i,hi,hb',_⟩ := firstOccurrence_spec hb
  obtain ⟨j,hj,hc',_⟩ := firstOccurrence_spec hc
  exact hb'.symm.trans ((congrArg I (Fin.ext (hi.trans (he.trans hj.symm)))).trans hc')

def stableKey (I : MultiIndex N p) (b : Fin N) : ℕ ×ₗ ℕ :=
  toLex (wordKey I b, firstOccurrence I b)

/-- A refinement of Definition 3. Equal positive multiplicities are
ordered by the position of their first occurrence. -/
def Canonical (I : MultiIndex N p) : Prop := Monotone (stableKey I)

theorem stableKey_permute (σ : Equiv.Perm (Fin N)) (I : MultiIndex N p) :
    stableKey (σ ∘ I) = stableKey I ∘ σ.symm := by
  funext b
  simp only [stableKey,Function.comp_apply,wordKey_permute,firstOccurrence_permute]

theorem Canonical.reduced (h : Canonical I) : Reduced I :=
  fun _ _ hbc => Prod.Lex.monotone_fst _ _ (h hbc)

theorem canonical_iff (I : MultiIndex N p) :
    Canonical I ↔ Reduced I ∧ ∀ b c, b ≤ c → multiplicity I b = multiplicity I c →
      firstOccurrence I b ≤ firstOccurrence I c := by
  constructor
  · refine fun h => ⟨h.reduced,fun b c hbc he => ?_⟩
    have ht := Prod.Lex.toLex_le_toLex.mp (h hbc)
    rcases ht with ht | ht
    · exact (ht.ne (wordKey_eq_iff.mpr he)).elim
    exact ht.2
  rintro ⟨h,ht⟩ b c hbc
  exact Prod.Lex.toLex_le_toLex.mpr ((h hbc).lt_or_eq.imp_right fun he =>
    ⟨he,ht b c hbc (wordKey_eq_iff.mp he)⟩)

def canonicalPermutation (I : MultiIndex N p) := (Tuple.sort (stableKey I)).symm

def canonicalWord (I : MultiIndex N p) : MultiIndex N p := canonicalPermutation I ∘ I

theorem canonicalWord_spec (I : MultiIndex N p) : Canonical (canonicalWord I) := by
  rw [Canonical, canonicalWord, stableKey_permute, canonicalPermutation, Equiv.symm_symm]
  exact Tuple.monotone_sort _

/-- Unused labels can be permuted arbitrarily without changing the word. -/
theorem Canonical.unique {σ τ : Equiv.Perm (Fin N)}
    (hσ : Canonical (σ ∘ I)) (hτ : Canonical (τ ∘ I)) : σ ∘ I = τ ∘ I := by
  have hM := Reduced.unique_signature hσ.reduced hτ.reduced
  unfold Canonical at hσ hτ
  rw [stableKey_permute] at hσ hτ
  have ht : stableKey (σ ∘ I) = stableKey (τ ∘ I) := by
    rw [stableKey_permute,stableKey_permute]
    exact Tuple.unique_monotone hσ hτ
  funext i
  have hi : 0 < multiplicity (σ ∘ I) ((σ ∘ I) i) :=
    (mem_image_iff_multiplicity_pos _ _).mp (mem_image_of_mem _ (mem_univ i))
  have hj : 0 < multiplicity (τ ∘ I) ((τ ∘ I) i) :=
    (mem_image_iff_multiplicity_pos _ _).mp (mem_image_of_mem _ (mem_univ i))
  rw [hM] at hi
  refine firstOccurrence_injective hi hj ?_
  have hh : firstOccurrence (σ ∘ I) ((σ ∘ I) i) = firstOccurrence (τ ∘ I) ((σ ∘ I) i) :=
    congrArg (fun x : ℕ ×ₗ ℕ => (ofLex x).2) (congrFun ht ((σ ∘ I) i))
  rw [← hh,firstOccurrence_permute,firstOccurrence_permute]
  simp

theorem existsUnique_canonical (I : MultiIndex N p) :
    ∃! J, Canonical J ∧ ∃ σ : Equiv.Perm (Fin N), J = σ ∘ I := by
  refine ⟨canonicalWord I,⟨canonicalWord_spec I,canonicalPermutation I,rfl⟩,?_⟩
  rintro J ⟨hJ,σ,rfl⟩
  exact Canonical.unique (τ := canonicalPermutation I) hJ (canonicalWord_spec I)

end JabinWang
