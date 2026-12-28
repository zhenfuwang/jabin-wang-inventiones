import JabinWang.ExistenceFieldCut

/-!
# An integrable factor read through a fixed projection
-/

namespace JabinWang
namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} {U : Ultrafilter ι}
  {v : Population N d T} {q : ι → Population N d T}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {π : SpaceTime N d → X} {g : X → ℝ} {k : SpaceTime N d → ℝ}

theorem measurable_bound (hk : MemLp k ∞ (region N d T)) :
    ∃ C : ℝ, ∀ᵐ z ∂region N d T, ‖k z‖ ≤ C := by
  obtain ⟨f,he,_,C,hC⟩ := bounded_version hk
  refine ⟨C,?_⟩
  filter_upwards [he] with z hz
  rw [Real.norm_eq_abs,hz]
  exact hC _

theorem law_absolutelyContinuous (v : Population N d T) : law v T ≪ region N d T :=
  withDensity_absolutelyContinuous _ _

theorem top_law (v : Population N d T) (hk : MemLp k ∞ (region N d T)) :
    MemLp k ∞ (law v T) := by
  obtain ⟨C,hC⟩ := measurable_bound hk
  exact memLp_top_of_bound (hk.1.mono_ac (law_absolutelyContinuous v)) C
    ((law_absolutelyContinuous v).ae_le hC)

theorem projected_integrable (hm : Measurable π) (he : (law v T).map π = ν)
    (hk : MemLp k ∞ (region N d T)) (hg : Measurable g) (hi : Integrable g ν) :
    Integrable (fun z => g (π z) * k z) (law v T) := by
  rw [← he] at hi
  exact ((integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hi).mul_of_top_left
    (top_law v hk)

theorem projected_bound (hm : Measurable π) (he : (law v T).map π = ν)
    {C : ℝ} (hC : ∀ᵐ z ∂region N d T, ‖k z‖ ≤ C)
    (hg : Measurable g) (hi : Integrable g ν) :
    ‖∫ z, g (π z) * k z ∂law v T‖ ≤ (∫ y, ‖g y‖ ∂ν) * C := by
  rw [← he] at hi ⊢
  rw [integral_map hm.aemeasurable hg.norm.aestronglyMeasurable,← integral_mul_const]
  have hi' := (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hi
  refine norm_integral_le_of_norm_le (hi'.norm.mul_const C) ?_
  filter_upwards [(law_absolutelyContinuous v).ae_le hC] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

theorem projected_difference {g' : X → ℝ} (hm : Measurable π)
    (he : (law v T).map π = ν) (hk : MemLp k ∞ (region N d T))
    {C : ℝ} (hC : ∀ᵐ z ∂region N d T, ‖k z‖ ≤ C)
    (hg : Measurable g) (hi : Integrable g ν) (hg' : Measurable g') (hi' : Integrable g' ν) :
    ‖(∫ z, g (π z) * k z ∂law v T) - ∫ z, g' (π z) * k z ∂law v T‖ ≤
      (∫ y, ‖g y - g' y‖ ∂ν) * C := by
  rw [← integral_sub (projected_integrable hm he hk hg hi)
    (projected_integrable hm he hk hg' hi')]
  simpa only [sub_mul] using projected_bound hm he hC (hg.sub hg') (hi.sub hi')

end Existence

end JabinWang
