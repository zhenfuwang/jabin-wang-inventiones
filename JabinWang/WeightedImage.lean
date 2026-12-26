import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Densities of weighted image measures

For a signed integrable weight b, construct a Lebesgue density of the
weighted image under a measurable map X. The change of variables also
holds for an unbounded observable whenever the original weighted
integral exists.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} [SigmaFinite ν] {X : Ω → Y} {b : Ω → ℝ}

/-- A density with the change of variables formula for integrable products. -/
structure WeightedImage (μ : Measure Ω) (X : Ω → Y) (b : Ω → ℝ)
    (ν : Measure Y) (p : Y → ℝ) : Prop where
  measurable : Measurable p
  integrable : Integrable p ν
  pair : ∀ {k : Y → ℝ}, Measurable k → Integrable (fun z => b z * k (X z)) μ →
    Integrable (fun y => p y * k y) ν ∧
      (∫ y, p y * k y ∂ν) = ∫ z, b z * k (X z) ∂μ

private theorem weightedImage_nonneg (hx : Measurable X) (ha : μ.map X ≪ ν)
    (hb : Integrable b μ) (hp : ∀ z, 0 ≤ b z) : ∃ p, WeightedImage μ X b ν p := by
  let w := fun z => ENNReal.ofReal (b z)
  have hw : AEMeasurable w μ := hb.aemeasurable.ennreal_ofReal
  have hfin : ∀ᵐ z ∂μ, w z < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure (μ.withDensity w) := isFiniteMeasure_withDensity (by
    unfold w
    rw [← ofReal_integral_eq_lintegral_ofReal hb (ae_of_all _ hp)]
    exact ENNReal.ofReal_ne_top)
  let m := (μ.withDensity w).map X
  have hm : m ≪ ν := ((withDensity_absolutelyContinuous μ w).map hx).trans ha
  let p := fun y => (m.rnDeriv ν y).toReal
  have hi := (integrable_rnDeriv_smul_iff (f := fun _ => (1 : ℝ)) hm).mpr (integrable_const _)
  refine ⟨p, (Measure.measurable_rnDeriv m ν).ennreal_toReal, by simpa [p] using hi, ?_⟩
  intro k hk hi
  have hik : Integrable k m := by
    unfold m
    rw [integrable_map_measure hk.aestronglyMeasurable hx.aemeasurable,
      integrable_withDensity_iff_integrable_smul₀' hw hfin]
    simpa only [Function.comp_apply, w, ENNReal.toReal_ofReal (hp _), smul_eq_mul] using hi
  refine ⟨(integrable_rnDeriv_smul_iff hm).mpr hik, ?_⟩
  refine (integral_rnDeriv_smul (f := k) hm).trans ?_
  unfold m
  rw [integral_map hx.aemeasurable hk.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hw hfin]
  simp only [w, ENNReal.toReal_ofReal (hp _), smul_eq_mul]

theorem exists_weightedImage (hx : Measurable X) (ha : μ.map X ≪ ν)
    (hb : Integrable b μ) : ∃ p, WeightedImage μ X b ν p := by
  let a := fun z => max (b z) 0
  let c := fun z => max (-b z) 0
  have hi : Integrable a μ := hb.pos_part
  have hj : Integrable c μ := hb.neg_part
  obtain ⟨p, hp⟩ := weightedImage_nonneg hx ha hi (fun _ => le_max_right _ _)
  obtain ⟨q, hq⟩ := weightedImage_nonneg hx ha hj (fun _ => le_max_right _ _)
  refine ⟨fun y => p y - q y, hp.measurable.sub hq.measurable, hp.integrable.sub hq.integrable, ?_⟩
  intro k hk h
  have ha' : Integrable (fun z => a z * k (X z)) μ := by
    refine h.mono (hi.aestronglyMeasurable.mul (hk.comp hx).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul, norm_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs (b z), abs_of_nonneg (le_max_right (b z) 0)]
    exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _)
  have he : (fun z => b z * k (X z)) = fun z => a z * k (X z) - c z * k (X z) := by
    funext z
    rw [← sub_mul]
    have hab : a z - c z = b z := by unfold a c; grind
    rw [hab]
  have hc' : Integrable (fun z => c z * k (X z)) μ := (ha'.sub h).congr (by
    rw [he]
    filter_upwards with z
    simp)
  obtain ⟨hu, hu'⟩ := hp.pair hk ha'
  obtain ⟨hv, hv'⟩ := hq.pair hk hc'
  simp only [sub_mul]
  exact ⟨hu.sub hv, by rw [integral_sub hu hv, hu', hv', he, integral_sub ha' hc']⟩

end JabinWang
