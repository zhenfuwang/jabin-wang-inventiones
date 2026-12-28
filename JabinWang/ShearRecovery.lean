import JabinWang.ShearSeries
import JabinWang.DensityImage

/-!
# Identification of a reconstructed density on the torus
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology ComplexConjugate RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

open UnitAddTorus

variable {f : Cell m → ℝ} {C : ℝ} {μ : Measure (Cell m)} [IsFiniteMeasure μ]

theorem cell_domination (hf : ∀ y, f y ≤ C) :
    lawOfDensity (torusVolume m) f ≤ ENNReal.ofReal C • torusVolume m := by
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun y => ENNReal.ofReal_le_ofReal (hf y))

theorem finite_bounded (hf : ∀ y, f y ≤ C) : IsFiniteMeasure (lawOfDensity (torusVolume m) f) :=
  ⟨lt_of_le_of_lt (cell_domination hf univ) (by simp)⟩

theorem coeff_density (hf : Measurable f) (n : Fin m → ℤ) :
    coeff (lawOfDensity (torusVolume m) f) n =
      ∫ y, (↑(max (f y) 0) : ℂ) * mode n y ∂torusVolume m := by
  rw [coeff,lawOfDensity,integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal',Complex.real_smul]

theorem coeff_difference (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ C) (n : Fin m → ℤ) :
    coeff (lawOfDensity (torusVolume m) f) n - coeff (lawOfDensity (torusVolume m) (-f)) n =
      ∫ y, (f y : ℂ) * mode n y ∂torusVolume m := by
  have hi {g : Cell m → ℝ} (hg : Measurable g) (h : ∀ y, ‖g y‖ ≤ C) :
      Integrable (fun y => (↑(max (g y) 0) : ℂ) * mode n y) (torusVolume m) := by
    refine Integrable.of_bound
      ((Complex.continuous_ofReal.measurable.comp (hg.max measurable_const)).mul
        (mode_continuous n).measurable).aestronglyMeasurable C (ae_of_all _ fun y => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (le_max_right _ _)]
    exact (mul_le_of_le_one_right (le_max_right _ _) (mode_bound n y)).trans
      (max_le ((le_abs_self _).trans (h y)) ((norm_nonneg _).trans (h y)))
  rw [coeff_density hf,coeff_density (f := -f) hf.neg,← integral_sub (hi hf hb)
    (hi (g := -f) hf.neg (fun y => by simpa using hb y))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [Pi.neg_apply]
  rw [← sub_mul,← Complex.ofReal_sub]
  have he : max (f y) 0 - max (-f y) 0 = f y := by
    rcases le_total 0 (f y) with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [he]

theorem density_of_coeff (ha : ∀ᵐ y ∂μ, y ∈ testCell m)
    (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ C)
    (h : ∀ n, (∫ y, (f y : ℂ) * mode n y ∂torusVolume m) = coeff μ n) :
    μ = lawOfDensity (torusVolume m) f := by
  let M := lawOfDensity (torusVolume m) f
  let L := lawOfDensity (torusVolume m) (-f)
  haveI : IsFiniteMeasure M := finite_bounded (fun y => (le_abs_self _).trans (hb y))
  haveI : IsFiniteMeasure L := finite_bounded (fun y => (neg_le_abs _).trans (hb y))
  have hx (g : Cell m → ℝ) :
      ∀ᵐ y ∂lawOfDensity (torusVolume m) g, y ∈ testCell m :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico))
  have he : μ + L = M := by
    refine coeff_unique (ae_add_measure_iff.mpr ⟨ha,hx _⟩) (hx _) fun n => ?_
    rw [coeff,integral_add_measure (mode_integrable _ _) (mode_integrable _ _)]
    exact eq_sub_iff_add_eq.mp ((h n).symm.trans (coeff_difference hf hb n).symm)
  have hac : L ≪ M := by
    rw [← he]
    intro s hs
    rw [Measure.add_apply,add_eq_zero] at hs
    exact hs.2
  have hz : L = 0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
    (withDensity_ofReal_mutuallySingular hf).symm
  rwa [hz,add_zero] at he

theorem reconstruct (ha : ∀ᵐ y ∂μ, y ∈ testCell m)
    {bnd : (Fin m → ℤ) → ℝ} (hs : Summable bnd) (hb : ∀ n, ‖coeff μ n‖ ≤ bnd n) :
    μ = lawOfDensity (torusVolume m) (reconstructed μ) :=
  density_of_coeff ha (reconstructed_continuous hs hb).measurable (reconstructed_bound hs hb)
    (series_pair hs hb)

end

end Shear

end JabinWang
