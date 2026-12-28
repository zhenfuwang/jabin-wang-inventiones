import JabinWang.ShearPower
import JabinWang.Entropy

/-!
# Normalized power singularities of finite entropy
-/

namespace JabinWang
namespace Shear

open MeasureTheory Set Filter Real Concentration
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

def mass (m : ℕ) (a : ℝ) := ∫ y, power a y ∂torusVolume m

def density (a : ℝ) (y : Cell m) := power a y / mass m a

theorem power_one_le (ha : 0 ≤ a) {y : Cell m} (hy : 0 < radius y) :
    1 ≤ power a y :=
  one_le_rpow_of_pos_of_le_one_of_nonpos hy ((radius_le _).trans (by norm_num)) (neg_nonpos.mpr ha)

theorem mass_pos (hm : 0 < m) (ha : 0 ≤ a) (hd : a < m) : 0 < mass m a := by
  have he := integral_mono_ae (integrable_const (μ := torusVolume m) (1 : ℝ))
    (power_integrable hm hd) ((radius_pos hm).mono fun _ h => power_one_le ha h)
  exact zero_lt_one.trans_le (by simpa [mass] using he)

theorem density_nonneg (hm : 0 < m) (ha : 0 ≤ a) (hd : a < m) (y : Cell m) :
    0 ≤ density a y :=
  div_nonneg (power_nonneg _ _) (mass_pos hm ha hd).le

theorem density_measurable (m : ℕ) (a : ℝ) : Measurable (density (m := m) a) :=
  (power_measurable m a).div_const _

/-- Spare integrability of the power absorbs the logarithm. -/
theorem log_integrable (hm : 0 < m) (ha : 0 ≤ a) (hd : a < m) :
    Integrable (fun y => power a y * Real.log (power a y)) (torusVolume m) := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (sub_pos.mpr hd)
  have h := (power_integrable hm (show a + δ < m by linarith)).const_mul (a / δ)
  have hu := power_measurable m a
  refine h.mono' (hu.mul hu.log).aestronglyMeasurable ?_
  filter_upwards [radius_pos hm] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (power_nonneg _ _) (log_nonneg (power_one_le ha hy)))]
  have hb := Real.log_le_sub_one_of_pos (rpow_pos_of_pos hy (-δ))
  rw [log_rpow hy] at hb
  have he : Real.log (power a y) ≤ a / δ * radius y ^ (-δ) := by
    rw [power,log_rpow hy,div_mul_eq_mul_div,le_div_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left hb ha]
  refine (mul_le_mul_of_nonneg_left he (power_nonneg _ _)).trans_eq ?_
  rw [power,power,neg_add,Real.rpow_add hy]
  ring

theorem finite (hm : 0 < m) (ha : 0 ≤ a) (hd : a < m) :
    FiniteEntropyDensity (torusVolume m) (density a) := by
  have hM := mass_pos hm ha hd
  refine ⟨ae_of_all _ (density_nonneg hm ha hd),?_,?_⟩
  · unfold density
    rw [integral_div,show (∫ y, power a y ∂torusVolume m) = mass m a from rfl,div_self hM.ne']
  have hi := ((log_integrable hm ha hd).sub
    ((power_integrable hm hd).mul_const (Real.log (mass m a)))).div_const (mass m a)
  refine hi.congr ?_
  filter_upwards [radius_pos hm] with y hy
  have hp := zero_lt_one.trans_le (power_one_le ha hy)
  simp only [density,Real.log_div hp.ne' hM.ne',Pi.sub_apply]
  ring

end

end Shear

end JabinWang
