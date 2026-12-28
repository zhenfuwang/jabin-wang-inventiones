import JabinWang.ShearFourier

/-!
# Orthogonality of the integer characters on the half-open cell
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

def mode (n : Fin m → ℤ) (y : Cell m) := mFourier n (wrap y)

theorem mode_continuous (n : Fin m → ℤ) : Continuous (mode n) :=
  (mFourier n).continuous.comp (wrap_continuous m)

theorem mode_bound (n : Fin m → ℤ) (y : Cell m) : ‖mode n y‖ ≤ 1 :=
  ((mFourier n).norm_coe_le_norm _).trans_eq mFourier_norm

theorem mode_zero (y : Cell m) : mode 0 y = 1 := by
  simp [mode,mFourier_zero]

theorem mode_neg (n : Fin m → ℤ) (y : Cell m) : mode (-n) y = conj (mode n y) :=
  mFourier_neg

theorem mode_sub (n j : Fin m → ℤ) (y : Cell m) :
    mode n y * mode (-j) y = mode (n - j) y := by
  rw [sub_eq_add_neg]
  exact mFourier_add.symm

variable {μ ν : Measure (Cell m)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem mode_integrable (μ : Measure (Cell m)) [IsFiniteMeasure μ] (n : Fin m → ℤ) :
    Integrable (mode n) μ :=
  Integrable.of_bound (mode_continuous n).aestronglyMeasurable 1 (ae_of_all _ (mode_bound n))

def coeff (μ : Measure (Cell m)) (n : Fin m → ℤ) := ∫ y, mode n y ∂μ

theorem coeff_neg (μ : Measure (Cell m)) (n : Fin m → ℤ) :
    coeff μ (-n) = conj (coeff μ n) := by
  simp only [coeff,mode_neg,integral_conj]

theorem coeff_bound [IsProbabilityMeasure μ] (n : Fin m → ℤ) :
    ‖coeff μ n‖ ≤ 1 := by
  simpa only [measureReal_univ_eq_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ (mode_bound n)))

theorem coeff_parts (n : Fin m → ℤ) :
    coeff μ n = (↑(∫ y, waveC n y ∂μ) : ℂ) + (↑(∫ y, waveS n y ∂μ) : ℂ) * Complex.I := by
  have h := integral_wave (μ := μ) (m := m) measurable_id n
  rw [integral_map ((wrap_continuous m).measurable.comp measurable_id).aemeasurable
    (mFourier n).continuous.aestronglyMeasurable] at h
  exact h

theorem coeff_unique (hμ : ∀ᵐ y ∂μ, y ∈ testCell m) (hν : ∀ᵐ y ∂ν, y ∈ testCell m)
    (h : ∀ n, coeff μ n = coeff ν n) : μ = ν := by
  have he : μ.map wrap = ν.map wrap := by
    refine measure_fourier fun n => ?_
    rw [integral_map (wrap_continuous m).measurable.aemeasurable
      (mFourier n).continuous.aestronglyMeasurable,integral_map
      (wrap_continuous m).measurable.aemeasurable (mFourier n).continuous.aestronglyMeasurable]
    exact h n
  have ha (M : Measure (Cell m)) (ha : ∀ᵐ y ∂M, y ∈ testCell m) :
      (M.map wrap).map unwrap = M := by
    rw [Measure.map_map (unwrap_measurable m) (wrap_continuous m).measurable]
    exact (Measure.map_congr (ha.mono fun _ hx => unwrap_wrap hx)).trans Measure.map_id
  exact (ha μ hμ).symm.trans ((congrArg (Measure.map unwrap) he).trans (ha ν hν))

theorem coeff_volume (n : Fin m → ℤ) :
    coeff (torusVolume m) n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [coeff,mode_zero]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  have hv : frequency n j ≠ 0 :=
    mul_ne_zero k_pos.ne' (Int.cast_ne_zero.mpr hj)
  have hc := (waveS_test n).integral_partial j
  have hs := (waveC_test n).integral_partial j
  simp only [waveS_partial,waveC_partial,Pi.smul_apply,smul_eq_mul,integral_const_mul] at hc hs
  rw [if_neg hn,coeff_parts,(mul_eq_zero.mp hc).resolve_left hv,
    (mul_eq_zero.mp hs).resolve_left (neg_ne_zero.mpr hv)]
  simp

end

end Shear

end JabinWang
