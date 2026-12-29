import JabinWang.JFA.EnergyPath

/-!
# Uniform interpolation between the endpoint phase norms

On a space of possibly infinite volume, a common L¹ and L∞ bound
controls every intermediate Lᵖ norm by the same constant.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {m : Measure Y} {f : Y → E} {B : ℝ} {r : ℝ≥0∞}

theorem endpoint_interpolation (hi : Integrable f m)
    (h1 : (∫ y, ‖f y‖ ∂m) ≤ B) (hb : ∀ᵐ y ∂m, ‖f y‖ ≤ B) (hr : 1 ≤ r) :
    eLpNorm f r m ≤ ENNReal.ofReal B := by
  by_cases ht : r = ∞
  · rw [ht,eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound hb
  have hs : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono ht hr
  have hn : 0 ≤ r.toReal - 1 := sub_nonneg.mpr hs
  have hpow (a : ℝ≥0∞) : a ^ r.toReal = a * a ^ (r.toReal - 1) := by
    simpa using ENNReal.rpow_add_of_nonneg (x := a) 1 (r.toReal-1) zero_le_one hn
  have he : (∫⁻ y, ‖f y‖ₑ ^ r.toReal ∂m) ≤ ENNReal.ofReal B ^ r.toReal := by
    calc
      _ ≤ ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal B ^ (r.toReal - 1) ∂m := by
        refine lintegral_mono_ae ?_
        filter_upwards [hb] with y hy
        rw [hpow]
        refine mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ hn) (zero_le _)
        rw [← ofReal_norm_eq_enorm]
        exact ENNReal.ofReal_le_ofReal hy
      _ ≤ _ := by
        rw [lintegral_mul_const'' _ hi.aestronglyMeasurable.enorm,
          ← ofReal_integral_norm_eq_lintegral_enorm hi,hpow]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h1) (zero_le _)
  rw [eLpNorm_eq_lintegral_rpow_enorm (zero_lt_one.trans_le hr).ne' ht]
  refine (ENNReal.rpow_le_rpow he (by positivity : 0 ≤ 1/r.toReal)).trans_eq ?_
  rw [← ENNReal.rpow_mul,mul_one_div_cancel (zero_lt_one.trans_le hs).ne',ENNReal.rpow_one]

/-- The same bound works at every time and for every exponent. -/
def UniformLp (m : Measure Y) (f : ℝ → Y → E) (T B : ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ r : ℝ≥0∞, 1 ≤ r → MemLp (f t) r m ∧ eLpNorm (f t) r m ≤ ENNReal.ofReal B

theorem uniform_lp_of_endpoints {u : ℝ → Y → E} {T : ℝ}
    (hi : ∀ t ∈ Icc 0 T, Integrable (u t) m ∧
      (∫ y, ‖u t y‖ ∂m) ≤ B ∧ ∀ᵐ y ∂m, ‖u t y‖ ≤ B) : UniformLp m u T B := by
  intro t ht r hr
  obtain ⟨h,g,b⟩ := hi t ht
  have hh := endpoint_interpolation h g b hr
  exact ⟨⟨h.aestronglyMeasurable,hh.trans_lt ENNReal.ofReal_lt_top⟩,hh⟩


end
end JabinWang.JFA
