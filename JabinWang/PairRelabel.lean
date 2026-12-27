import JabinWang.PairSupport

/-!
# Relabeling the endpoints of an interaction word
-/

namespace JabinWang
open Finset

variable {N p q : ℕ}

abbrev PairWord (N p : ℕ) := MultiIndex N p × MultiIndex N p

namespace PairWord

def labels (w : PairWord N p) : Finset (Fin N) := univ.image w.1 ∪ univ.image w.2

def relabel (e : Fin q ↪ Fin N) (w : PairWord q p) : PairWord N p :=
  (e ∘ w.1, e ∘ w.2)

theorem labels_relabel (e : Fin q ↪ Fin N) (w : PairWord q p) :
    labels (relabel e w) = (labels w).image e := by
  simp only [labels,relabel,image_union,image_image,Function.comp_def]

theorem relabel_injective (e : Fin q ↪ Fin N) :
    Function.Injective (relabel (p := p) e) := by
  intro w v h
  exact Prod.ext (funext fun i => e.injective (congrFun (congrArg Prod.fst h) i))
    (funext fun i => e.injective (congrFun (congrArg Prod.snd h) i))

theorem relabel_surjective (e : Fin q ↪ Fin N) (w : PairWord N p)
    (h : labels w = univ.image e) :
    ∃ v : PairWord q p, labels v = univ ∧ relabel e v = w := by
  have ha (i : Fin p) : ∃ j, e j = w.1 i := by
    have hi : w.1 i ∈ labels w := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    rw [h] at hi
    exact (mem_image.mp hi).imp fun _ ht => ht.2
  have hb (i : Fin p) : ∃ j, e j = w.2 i := by
    have hi : w.2 i ∈ labels w := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    rw [h] at hi
    exact (mem_image.mp hi).imp fun _ ht => ht.2
  choose I hI using ha
  choose J hJ using hb
  have hw : relabel e (I,J) = w := Prod.ext (funext hI) (funext hJ)
  refine ⟨(I,J),image_injective e.injective ?_,hw⟩
  rw [← labels_relabel,hw,h]

/-- Sum over each subset of labels of size q by recycling the full
support words on q letters. Each subset has one increasing enumeration. -/
theorem sum_on_labels (s : Finset (Fin N)) (hs : s.card = q)
    (f : PairWord N p → ℝ) (g : PairWord q p → ℝ)
    (he : ∀ (e : Fin q ↪ Fin N) w, f (relabel e w) = g w) :
    ∑ w : PairWord N p with labels w = s, f w =
      ∑ w : PairWord q p with labels w = univ, g w := by
  let e := (s.orderEmbOfFin hs).toEmbedding
  have hr : univ.image e = s := image_orderEmbOfFin_univ s hs
  symm
  refine sum_bij (fun w _ => relabel e w) ?_ (fun _ _ _ _ h => relabel_injective e h) ?_
    (fun w _ => (he e w).symm)
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,by rw [labels_relabel,(mem_filter.mp hw).2,hr]⟩
  · intro w hw
    obtain ⟨v,hv,hw'⟩ := relabel_surjective e w ((mem_filter.mp hw).2.trans hr.symm)
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,hw'⟩

end PairWord

end JabinWang
