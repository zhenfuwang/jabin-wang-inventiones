import JabinWang.PairTestLaw
import JabinWang.YoungSquare
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Averaging unobserved coordinates in a finite product
-/

namespace JabinWang
namespace CoordinateProjection

open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {N k : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : (Fin N → X) → ℝ}

noncomputable abbrev law (μ : Measure X) (N : ℕ) := Measure.pi fun _ : Fin N => μ

/-- Use the coordinates in S from the first copy and the rest from the second. -/
def mix (S : Finset (Fin N)) (x y : Fin N → X) (i : Fin N) :=
  if i ∈ S then x i else y i

theorem preserves (μ : Measure X) [IsProbabilityMeasure μ] (S : Finset (Fin N)) :
    MeasurePreserving (Function.uncurry (mix (X := X) S))
      ((law μ N).prod (law μ N)) (law μ N) := by
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) (· ∈ S)
  have hh := h.symm.comp ((measurePreserving_fst.comp h).prod (measurePreserving_snd.comp h))
  exact hh

noncomputable def keep (μ : Measure X) (S : Finset (Fin N)) (f : (Fin N → X) → ℝ)
    (x : Fin N → X) : ℝ :=
  ∫ y, f (mix S x y) ∂law μ N

theorem measurable_keep (μ : Measure X) [IsProbabilityMeasure μ] (S : Finset (Fin N))
    (hf : Measurable f) : Measurable (keep μ S f) :=
  (hf.comp (preserves μ S).measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem integral_keep (S : Finset (Fin N)) (hf : Measurable f) (hi : Integrable f (law μ N)) :
    (∫ x, keep μ S f x ∂law μ N) = ∫ x, f x ∂law μ N := by
  have hp := preserves μ S
  exact (integral_prod _ (hp.integrable_comp_of_integrable hi)).symm.trans
    (integral_preserving hp hf)

theorem keep_sq (S : Finset (Fin N)) (hf : Measurable f) (hi : MemLp f 2 (law μ N)) :
    MemLp (keep μ S f) 2 (law μ N) := by
  have h := (hi.comp_measurePreserving (preserves μ S)).integrable_sq
  have hm := measurable_keep μ S hf
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine h.integral_prod_left.mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [h.prod_right_ae] with x hx
  have he := weighted_square (μ := law μ N) (k := fun _ => 1) (g := fun y => f (mix S x y))
    (integrable_const _) (by simpa only [abs_one, one_mul] using hx)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa [keep, Function.uncurry] using he

theorem nested (S T : Finset (Fin N)) (hf : Measurable f) (hi : Integrable f (law μ N)) :
    keep μ S (keep μ T f) =ᵐ[law μ N] keep μ (S ∩ T) f := by
  filter_upwards [((preserves μ (S ∩ T)).integrable_comp_of_integrable hi).prod_right_ae] with x hx
  have hh := preserves μ T
  have hm := hf.comp ((preserves μ (S ∩ T)).measurable.comp
    (measurable_const (a := x) |>.prodMk measurable_id))
  have eq (y z : Fin N → X) :
      mix T (mix S x y) z = mix (S ∩ T) x (mix T y z) := by
    ext i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [mix, hs, ht]
  simp only [keep, eq]
  exact (integral_prod _ (hh.integrable_comp_of_integrable hx)).symm.trans
    (integral_preserving hh hm)

theorem keep_univ (μ : Measure X) [IsProbabilityMeasure μ] (f : (Fin N → X) → ℝ) :
    keep μ univ f = f := by
  funext x
  have eq (y : Fin N → X) : mix univ x y = x := by ext; simp [mix]
  simp [keep, eq]

theorem keep_empty (μ : Measure X) [IsProbabilityMeasure μ] (f : (Fin N → X) → ℝ) :
    keep μ ∅ f = fun _ => ∫ y, f y ∂law μ N := by
  funext x
  have eq (x y : Fin N → X) : mix ∅ x y = y := by ext; simp [mix]
  simp [keep, eq]

theorem keep_sub (S : Finset (Fin N)) (hi : Integrable f (law μ N))
    (hj : Integrable g (law μ N)) :
    keep μ S (f - g) =ᵐ[law μ N] keep μ S f - keep μ S g := by
  have hp := preserves μ S
  filter_upwards [(hp.integrable_comp_of_integrable hi).prod_right_ae,
    (hp.integrable_comp_of_integrable hj).prod_right_ae] with x hx hy
  exact integral_sub hx hy

theorem fixed {S T : Finset (Fin N)} (hst : S ⊆ T) (μ : Measure X)
    (f : (Fin N → X) → ℝ) (x y : Fin N → X) :
    keep μ S f (mix T x y) = keep μ S f x := by
  have eq (z : Fin N → X) : mix S (mix T x y) z = mix S x z := by
    ext i
    by_cases hi : i ∈ S
    · simp [mix, hi, hst hi]
    · simp [mix, hi]
  simp only [keep, eq]

theorem pairing {S T : Finset (Fin N)} (hst : S ⊆ T)
    (hf : Measurable f) (hi : MemLp f 2 (law μ N))
    (hg : Measurable g) (hj : MemLp g 2 (law μ N)) :
    (∫ x, keep μ T f x * keep μ S g x ∂law μ N) =
      ∫ x, f x * keep μ S g x ∂law μ N := by
  have h := integral_keep T (hf.mul (measurable_keep μ S hg))
    (hi.integrable_mul (keep_sq S hg hj))
  refine Eq.trans ?_ h
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change keep μ T f x * keep μ S g x = ∫ y, f (mix T x y) * keep μ S g (mix T x y) ∂law μ N
  simp_rw [fixed hst, integral_mul_const]
  rfl

end CoordinateProjection

end JabinWang
