import JabinWang.ExchangeableProjection
import JabinWang.MarginalDensity

/-!
# Identifying coordinate projections with marginal densities
-/

namespace JabinWang
namespace CoordinateProjection

open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {N k : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : (Fin N → X) → ℝ}

def labels (a : Fin k ↪ Fin N) := univ.map a

theorem card_labels (a : Fin k ↪ Fin N) : (labels a).card = k := by simp [labels]

theorem exists_labels (S : Finset (Fin N)) :
    ∃ a : Fin S.card ↪ Fin N, labels a = S := by
  let a := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  refine ⟨a, ?_⟩
  ext i
  rw [labels, mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (S.equivFin.symm j).property
  · intro hi
    refine ⟨S.equivFin ⟨i,hi⟩,mem_univ _,?_⟩
    exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨i,hi⟩)

theorem mix_labels (a : Fin k ↪ Fin N) (x y : Fin N → X) :
    mix (labels a) x y = (splitParticles a).symm (x ∘ a, (splitParticles a y).2) := by
  apply (splitParticles a).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    change mix (labels a) x y (a i) = x (a i)
    exact if_pos (show a i ∈ labels a from mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  · funext i
    change mix (labels a) x y i.val = y i.val
    rw [mix, if_neg]
    rintro ha
    obtain ⟨j,_,hj⟩ := mem_map.mp ha
    exact i.property ⟨j,hj⟩

theorem keep_labels (μ : Measure X) [IsProbabilityMeasure μ] (a : Fin k ↪ Fin N)
    (hf : Measurable f) (x : Fin N → X) :
    keep μ (labels a) f x = marginalDensity μ a f (x ∘ a) := by
  simp only [keep, mix_labels]
  exact integral_preserving (measurePreserving_snd.comp (measurePreserving_splitParticles μ a))
    (hf.comp ((splitParticles a).symm.measurable.comp (measurable_const.prodMk measurable_id)))

theorem marginal_memLp (a : Fin k ↪ Fin N) (hf : Measurable f)
    (hi : MemLp f 2 (law μ N)) :
    MemLp (marginalDensity μ a f) 2 (law μ k) := by
  have h := keep_sq (labels a) hf hi
  rw [funext (keep_labels μ a hf)] at h
  have hm := measurable_marginalDensity μ a hf
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  exact ((measurePreserving_projection μ a).integrable_comp
    (hm.pow_const 2).aestronglyMeasurable).mp h.integrable_sq

theorem centered_energy (a : Fin k ↪ Fin N) (hf : Measurable f)
    (hi : Integrable f (law μ N)) (c : ℝ) :
    energy μ (fun x => f x - c) (labels a) =
      ∫ y, (marginalDensity μ a f y - c)^2 ∂law μ k := by
  have h := keep_sub (labels a) hi (integrable_const c)
  have eq (x : Fin N → X) : keep μ (labels a) (fun _ => c) x = c := by simp [keep]
  have hm := measurable_marginalDensity μ a hf
  refine Eq.trans (integral_congr_ae (h.pow_const 2)) ?_
  simp only [Pi.pow_apply, Pi.sub_apply, keep_labels μ a hf, eq]
  exact integral_preserving (measurePreserving_projection μ a)
    ((hm.sub measurable_const).pow_const 2)

end CoordinateProjection

end JabinWang
