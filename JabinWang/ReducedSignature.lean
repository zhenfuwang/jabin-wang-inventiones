import JabinWang.ReducedWord

/-!
# Relabeling and uniqueness of the sorted multiplicity vector
-/

namespace JabinWang

open Finset
variable {N p : ℕ} {I J : MultiIndex N p} {b c : Fin N}

theorem multiplicity_permute (σ : Equiv.Perm (Fin N)) (I : MultiIndex N p) (b : Fin N) :
    multiplicity (σ ∘ I) b = multiplicity I (σ.symm b) := by
  simp only [multiplicity,Function.comp_apply,σ.apply_eq_iff_eq_symm_apply]

theorem wordKey_permute (σ : Equiv.Perm (Fin N)) (I : MultiIndex N p) :
    wordKey (σ ∘ I) = wordKey I ∘ σ.symm := by
  funext b
  simp only [wordKey, Function.comp_apply, multiplicity_permute]

theorem wordKey_eq_iff {J : MultiIndex N p} :
    wordKey I b = wordKey J c ↔ multiplicity I b = multiplicity J c := by
  have hi := multiplicity_le_length I b
  have hj := multiplicity_le_length J c
  unfold wordKey
  split <;> split <;> omega

theorem singletonCount_permute (σ : Equiv.Perm (Fin N)) (I : MultiIndex N p) :
    singletonCount (σ ∘ I) = singletonCount I := by
  have ht := Equiv.sum_comp σ.symm
    (fun c => if multiplicity I c = 1 then (1:ℕ) else 0)
  simpa only [singletonCount, multiplicity_permute, ← sum_filter, sum_const,
    smul_eq_mul,mul_one] using ht

theorem repeatedCount_permute (σ : Equiv.Perm (Fin N)) (I : MultiIndex N p) :
    repeatedCount (σ ∘ I) = repeatedCount I := by
  have ht := Equiv.sum_comp σ.symm
    (fun c => if 1 < multiplicity I c then (1:ℕ) else 0)
  simpa only [repeatedCount, multiplicity_permute, ← sum_filter, sum_const,
    smul_eq_mul,mul_one] using ht

/-- Every orbit contains a word in the reduced set of Definition 3. -/
theorem exists_reduced (I : MultiIndex N p) :
    ∃ σ : Equiv.Perm (Fin N), Reduced (σ ∘ I) := by
  refine ⟨(Tuple.sort (wordKey I)).symm,?_⟩
  rw [Reduced, wordKey_permute, Equiv.symm_symm]
  exact Tuple.monotone_sort _

/-- Relabelings in reduced form have the same multiplicity vector.
Ties can still give different words. -/
theorem Reduced.unique_signature {σ τ : Equiv.Perm (Fin N)}
    (hσ : Reduced (σ ∘ I)) (hτ : Reduced (τ ∘ I)) :
    multiplicity (σ ∘ I) = multiplicity (τ ∘ I) := by
  unfold Reduced at hσ hτ
  rw [wordKey_permute] at hσ hτ
  have ht : wordKey (σ ∘ I) = wordKey (τ ∘ I) := by
    rw [wordKey_permute,wordKey_permute]
    exact Tuple.unique_monotone hσ hτ
  exact funext fun b => wordKey_eq_iff.mp (congrFun ht b)

theorem Reduced.permute_iff (h : Reduced I) (σ : Equiv.Perm (Fin N)) :
    Reduced (σ ∘ I) ↔ ∀ b, multiplicity I (σ b) = multiplicity I b := by
  constructor
  · intro hr b
    have ht := Reduced.unique_signature (σ := Equiv.refl _) (I := I) h hr
    simpa only [Equiv.coe_refl, Function.id_comp, multiplicity_permute, σ.symm_apply_apply] using
      congrFun ht (σ b)
  intro he
  have ht : wordKey (σ ∘ I) = wordKey I := by
    refine funext fun b => wordKey_eq_iff.mpr ?_
    rw [multiplicity_permute, ← he (σ.symm b), σ.apply_symm_apply]
  rwa [Reduced,ht]

end JabinWang
