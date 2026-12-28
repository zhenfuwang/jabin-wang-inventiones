import JabinWang.ReducedUniqueness
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

/-!
# Counting the preimages of a canonical word
-/

namespace JabinWang

open Finset
variable {N p : ℕ} {I J : MultiIndex N p} {b c : Fin N}

/-- Unlike a signature, this representative records which positions agree. -/
def canonicalWords (N p : ℕ) : Finset (MultiIndex N p) := univ.image canonicalWord

theorem mem_canonicalWords : I ∈ canonicalWords N p ↔ Canonical I := by
  constructor
  · intro h
    obtain ⟨J,_,rfl⟩ := mem_image.mp h
    exact canonicalWord_spec J
  exact fun h => mem_image.mpr ⟨I,mem_univ _,h.canonicalWord_eq⟩

/-- A word in this orbit is specified by an injection on the used labels.
The extension to a permutation on all labels is immaterial. -/
theorem card_canonical_fiber (I : MultiIndex N p) :
    (univ.filter fun J : MultiIndex N p => canonicalWord J = canonicalWord I).card =
      N.descFactorial (singletonCount I + repeatedCount I) := by
  classical
  let S := univ.image I
  let w (i : Fin p) : ↥S := ⟨I i, mem_image_of_mem _ (mem_univ i)⟩
  have hc : (univ : Finset (↥S ↪ Fin N)).card = N.descFactorial S.card := by
    rw [card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
  rw [used_count,← hc]
  symm
  refine card_bij (fun e _ => e ∘ w) ?_ ?_ ?_
  · intro e _
    refine mem_filter.mpr ⟨mem_univ _,canonicalWord_eq_iff.mpr ?_⟩
    let u := Equiv.ofInjective e e.injective
    refine ⟨u.extendSubtype,funext fun i => ?_⟩
    exact (u.extendSubtype_apply_of_mem (I i) (w i).property).symm
  · intro e _ f _ h
    ext ⟨b,hb⟩ : 1
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact congrFun h i
  intro J hJ
  obtain ⟨σ,rfl⟩ := canonicalWord_eq_iff.mp (mem_filter.mp hJ).2
  exact ⟨(Function.Embedding.subtype _).trans σ.toEmbedding,mem_univ _,rfl⟩

/-- Sum once per orbit, with the exact multiplicity of its representative. -/
theorem sum_canonical (f : MultiIndex N p → ℝ) :
    (∑ I, f (canonicalWord I)) =
      ∑ I ∈ canonicalWords N p,
        (N.descFactorial (singletonCount I + repeatedCount I) : ℝ) * f I := by
  have hm : ∀ I ∈ (univ : Finset (MultiIndex N p)), canonicalWord I ∈ canonicalWords N p :=
    fun I h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun I hI => ?_
  have hc := card_canonical_fiber I
  rw [(mem_canonicalWords.mp hI).canonicalWord_eq] at hc
  rw [sum_congr rfl (g := fun _ => f I) (fun J hJ => congrArg f (mem_filter.mp hJ).2),
    sum_const,hc,nsmul_eq_mul]
end JabinWang
