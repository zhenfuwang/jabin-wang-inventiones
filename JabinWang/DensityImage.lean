import JabinWang.DensityOverlap
import JabinWang.EntropyDual
import JabinWang.PairTestLaw

/-!
# Densities seen through a volume-preserving observation
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p q : X → ℝ} {u v : Y → ℝ} {P : X → Y}

/-- The density u gives the distribution of the observation P under
the law with density p. Both reference measures are fixed. -/
structure DensityImage (μ : Measure X) (ν : Measure Y) (P : X → Y)
    (p : X → ℝ) (u : Y → ℝ) : Prop where
  preserves : MeasurePreserving P μ ν
  input : Measurable p
  nonneg : ∀ᵐ x ∂μ, 0 ≤ p x
  mass : (∫ x, p x ∂μ) = 1
  measurable : Measurable u
  positive : ∀ y, 0 ≤ u y
  normalized : (∫ y, u y ∂ν) = 1
  law : (lawOfDensity μ p).map P = lawOfDensity ν u

theorem density_image [SigmaFinite ν] (hP : MeasurePreserving P μ ν) (hp : Measurable p)
    (hn : ∀ᵐ x ∂μ, 0 ≤ p x) (hm : (∫ x, p x ∂μ) = 1) :
    ∃ u, DensityImage μ ν P p u := by
  let m := (lawOfDensity μ p).map P
  haveI := lawOfDensity_probability hn hm
  haveI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map hP.measurable.aemeasurable
  have ha : m ≪ ν := ((withDensity_absolutelyContinuous μ _).map hP.measurable).trans
    (by rw [hP.map_eq])
  let u := fun y => (m.rnDeriv ν y).toReal
  refine ⟨u,hP,hp,hn,hm,(Measure.measurable_rnDeriv m ν).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · simpa [u] using integral_rnDeriv_smul (f := fun _ => (1 : ℝ)) ha
  · refine ((withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ ha)).symm
    filter_upwards [Measure.rnDeriv_lt_top m ν] with y hy
    exact ENNReal.ofReal_toReal hy.ne

theorem density_integral (hp : Measurable p) (hn : ∀ᵐ x ∂μ, 0 ≤ p x) (f : X → ℝ) :
    (∫ x, f x ∂lawOfDensity μ p) = ∫ x, p x * f x ∂μ := by
  rw [lawOfDensity,integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hn.mono fun x hx => ?_)
  simp only [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem density_integrable (hp : Measurable p) (hn : ∀ᵐ x ∂μ, 0 ≤ p x) (f : X → ℝ) :
    Integrable f (lawOfDensity μ p) ↔ Integrable (fun x => p x * f x) μ := by
  rw [lawOfDensity,integrable_withDensity_iff_integrable_smul₀' hp.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (hn.mono fun x hx => ?_)
  simp only [ENNReal.toReal_ofReal hx,smul_eq_mul]

namespace DensityImage

variable (h : DensityImage μ ν P p u)
include h

theorem pair {f : Y → ℝ} (hf : Measurable f) :
    (∫ x, p x * f (P x) ∂μ) = ∫ y, u y * f y ∂ν := by
  rw [← density_integral h.input h.nonneg,← density_integral h.measurable (ae_of_all _ h.positive),
    ← h.law,integral_map h.preserves.measurable.aemeasurable hf.aestronglyMeasurable]

theorem pair_integrable {f : Y → ℝ} (hf : Measurable f) :
    Integrable (fun x => p x * f (P x)) μ ↔ Integrable (fun y => u y * f y) ν := by
  rw [← density_integrable h.input h.nonneg,← density_integrable h.measurable (ae_of_all _ h.positive),
    ← h.law,integrable_map_measure hf.aestronglyMeasurable h.preserves.measurable.aemeasurable]
  rfl

theorem vacuum : ∀ᵐ x ∂μ, u (P x) = 0 → p x = 0 := by
  have hy : ∀ᵐ y ∂(lawOfDensity μ p).map P, u y ≠ 0 := by
    rw [h.law]
    refine (ae_withDensity_iff h.measurable.ennreal_ofReal).mpr (ae_of_all _ fun y hy he => ?_)
    exact hy (by simp [he])
  have hx := (ae_withDensity_iff h.input.ennreal_ofReal).mp
    (ae_of_ae_map h.preserves.measurable.aemeasurable hy)
  filter_upwards [hx,h.nonneg] with x ha hb he
  exact le_antisymm (le_of_not_gt fun hc => ha (ENNReal.ofReal_pos.mpr hc).ne' he) hb

theorem test {f : Y → ℝ} (hf : Measurable f) :
    entropyTest μ p (fun _ => 1) (fun x => f (P x)) = entropyTest ν u (fun _ => 1) f := by
  simp only [entropyTest,one_mul,h.pair hf]
  rw [integral_preserving h.preserves (g := fun y => Real.exp (f y)) hf.exp]

end DensityImage

end JabinWang
