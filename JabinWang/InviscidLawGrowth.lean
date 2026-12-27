import JabinWang.DelortSlice

/-!
# Transferring linear moment growth between comparable measures

The loss from changing a measure by a factor at most D is at most
D in every positive integer moment when D is at least one.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {f g : X → ℝ} {B D : ℝ}

theorem LpGrowth.of_measure_bound (hf : LpGrowth μ f B) (hD : 1 ≤ D)
    (hμ : ν ≤ ENNReal.ofReal D • μ) : LpGrowth ν f (D * B) := by
  intro n hn
  obtain ⟨hi,hb⟩ := hf n hn
  have hD' := zero_le_one.trans hD
  have hj := hi.smul_measure (ENNReal.ofReal_ne_top (r := D))
  refine ⟨hj.mono_measure hμ, (ENNReal.toReal_mono hj.eLpNorm_ne_top
    (eLpNorm_mono_measure f hμ)).trans ?_⟩
  rw [eLpNorm_smul_measure_of_ne_top (by simp), smul_eq_mul, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hD', ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.rpow_le_self_of_one_le hD (one_div_le_one_div_of_le zero_lt_one hn' |>.trans
    (by norm_num))
  rw [mul_left_comm (n : ℝ)]
  exact mul_le_mul he hb ENNReal.toReal_nonneg hD'

theorem LpGrowth.of_domination (hf : LpGrowth μ f B) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ f x) : LpGrowth μ g B := by
  intro n hn
  obtain ⟨hi,hb⟩ := hf n hn
  refine ⟨hi.mono' hg.aestronglyMeasurable h, ?_⟩
  exact (ENNReal.toReal_mono hi.eLpNorm_ne_top (eLpNorm_mono_ae
    (h.mono fun x hx => hx.trans (Real.le_norm_self _)))).trans hb

namespace Inviscid
open FirstOrder
variable {d : ℕ} {r a : Cell d → ℝ} {c C : ℝ}

theorem volume_le_law (hc : 0 < c) (hr : ∀ x, c ≤ r x) :
    torusVolume d ≤ ENNReal.ofReal (max 1 (1/c)) • law r := by
  unfold law
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (withDensity_one (μ := torusVolume d)).symm.le (withDensity_mono ?_)
  filter_upwards with x
  have hh := mul_le_mul (le_max_right 1 (1/c)) (hr x) hc.le (zero_le_one.trans (le_max_left _ _))
  rw [one_div_mul_cancel hc.ne'] at hh
  simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_mul (zero_le_one.trans (le_max_left _ _))]
  exact ENNReal.one_le_ofReal.mpr hh

theorem law_le_volume (hr : ∀ x, r x ≤ C) :
    law r ≤ ENNReal.ofReal (max 1 C) • torusVolume d := by
  rw [law, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal
    ((hr x).trans (le_max_right _ _)))

end Inviscid
end JabinWang
