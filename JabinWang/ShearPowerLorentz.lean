import JabinWang.ShearComparison
import JabinWang.AbsoluteMultiplier

/-!
# Weak critical integrability for inverse-distance singularities
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {c : Cell m}

theorem power_lorentz (hm : 0 < m) (ha : a ≤ 1) :
    LorentzBound (torusVolume m) m (power a) 2 := by
  refine ⟨by norm_num,power_measurable _ _,fun t ht => ?_⟩
  have hB : {y : Cell m | t ≤ |power a y|} ≤ᵐ[torusVolume m]
      Metric.closedBall (-offset m) (t⁻¹) := by
    filter_upwards [radius_regular hm] with y hy
    change t ≤ |power a y| → y ∈ Metric.closedBall (-offset m) (t⁻¹)
    rw [abs_of_nonneg (power_nonneg _ _)]
    intro h
    have hu := h.trans (power_mono hy.2 ha)
    rw [power,Real.rpow_neg_one] at hu
    rw [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add,← radius_eq hy.1]
    exact (le_inv_comm₀ hy.2 ht).mpr hu
  have he := (measure_mono_ae hB).trans (Measure.restrict_le_self _)
  rw [Real.volume_pi_closedBall _ (inv_nonneg.mpr ht.le),Fintype.card_fin,← div_eq_mul_inv] at he
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem power_multiplier (hm : 1 < m) (ha : a ≤ 1) :
    TorusMultiplier (power (m := m) a) :=
  (power_lorentz (by omega : 0 < m) ha).multiplier hm

end

end Shear

end JabinWang
