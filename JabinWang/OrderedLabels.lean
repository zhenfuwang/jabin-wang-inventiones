import JabinWang.LabelCover
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Uniform sampling of distinct labels without replacement
-/

namespace JabinWang
open Finset

variable {N k : ℕ}

/-- All ordered samples of k distinct labels give each label the same
multiplicity, regardless of the relative order of the sample. -/
theorem ordered_cover (hk : 0 < k) (hle : k ≤ N) :
    ∃ m : ℕ, 0 < m ∧ LabelCover (fun a : Fin k ↪ Fin N => a) m := by
  classical
  let a := Fin.castLEEmb hle
  let i := a ⟨0,hk⟩
  let A := fun a : Fin k ↪ Fin N => a
  refine ⟨(observing A i).card,card_pos.mpr ⟨a,mem_observing.mpr ⟨⟨0,hk⟩,rfl⟩⟩,?_⟩
  intro j
  let e := Equiv.embeddingCongr (Equiv.refl (Fin k)) (Equiv.swap i j)
  have he : observing A j = (observing A i).image e := by
    ext b
    obtain ⟨c,rfl⟩ := e.surjective b
    rw [mem_observing,mem_image]
    constructor
    · rintro ⟨l,hl⟩
      refine ⟨c,mem_observing.mpr ⟨l,?_⟩,rfl⟩
      exact (Equiv.swap i j).injective (hl.trans (Equiv.swap_apply_left i j).symm)
    rintro ⟨b,hb,heq⟩
    have hbc := e.injective heq
    subst b
    obtain ⟨l,hl⟩ := mem_observing.mp hb
    exact ⟨l,(congrArg (Equiv.swap i j) hl).trans (Equiv.swap_apply_left i j)⟩
  rw [show observing (fun a : Fin k ↪ Fin N => a) j = _ from he,card_image_of_injective _ e.injective]

end JabinWang
