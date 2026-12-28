import JabinWang.DiracObstruction
import JabinWang.CellShift
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Power singularities on the transverse torus
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

/-- Centering the pole inside the fundamental cell avoids any boundary
convention for its value. Real powers with negative exponent give it
value zero at the pole. -/
def offset (m : ℕ) : Cell m := fun _ => -(1 / 2)

def radius (y : Cell m) := ‖center (y + offset m)‖

def power (a : ℝ) (y : Cell m) := radius y ^ (-a)

theorem radius_nonneg (y : Cell m) : 0 ≤ radius y := norm_nonneg _

theorem radius_le (y : Cell m) : radius y ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  exact abs_sub_round _

theorem radius_measurable (m : ℕ) : Measurable (radius (m := m)) := by
  have he : (fun y : Cell m => center (y + offset m)) =
      fun y j => Int.fract (y j) - 1 / 2 := by
    ext y j
    simp only [center,offset,Pi.add_apply,round_eq,neg_add_cancel_right,Int.fract]
    ring_nf
  unfold radius
  simp_rw [congrFun he]
  exact (measurable_pi_lambda _ fun j => (measurable_pi_apply j).fract.sub_const _).norm

theorem radius_periodic (z : Fin m → ℤ) :
    Function.Periodic radius (fun j => (z j : ℝ)) := by
  intro x
  unfold radius
  congr 1
  ext j
  simp only [center,Pi.add_apply,add_right_comm (x j) (z j : ℝ),round_add_intCast,Int.cast_add]
  ring

theorem radius_eq {y : Cell m} (hy : y ∈ testCell m) :
    radius y = ‖y + offset m‖ := by
  unfold radius
  congr 1
  ext j
  have hj := hy j trivial
  have hz : round ((y + offset m) j) = 0 := by
    rw [round_eq_zero_iff]
    simp only [Pi.add_apply,offset]
    exact ⟨by linarith [hj.1],by linarith [hj.2]⟩
  simp only [center,hz,Int.cast_zero,sub_zero]

theorem radius_pos (hm : 0 < m) : ∀ᵐ y ∂torusVolume m, 0 < radius y := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have he : ∀ᵐ y ∂torusVolume m, y ≠ -offset m := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  have hc : ∀ᵐ y ∂torusVolume m, y ∈ testCell m :=
    ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  filter_upwards [hc,he] with y hy hn
  rw [radius_eq hy,norm_pos_iff]
  exact mt eq_neg_of_add_eq_zero_left hn

theorem power_measurable (m : ℕ) (a : ℝ) : Measurable (power (m := m) a) :=
  (radius_measurable m).pow_const _

theorem power_nonneg (a : ℝ) (y : Cell m) : 0 ≤ power a y :=
  Real.rpow_nonneg (radius_nonneg _) _

theorem power_periodic (a : ℝ) (z : Fin m → ℤ) :
    Function.Periodic (power a) (fun j => (z j : ℝ)) :=
  fun x => congrArg (· ^ (-a)) (radius_periodic z x)

/-- Polar coordinates for the sup norm give the full integrability
range up to the transverse dimension. -/
theorem power_integrable (hm : 0 < m) (ha : a < m) :
    Integrable (power a) (torusVolume m) := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let f := (Iio (1:ℝ)).indicator fun t => t ^ (-a)
  have h : Integrable (fun x : Cell m => f ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar volume (f := f)]
    simp only [Cell,Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
    have he : (fun y : ℝ => y ^ (m - 1) * f y) =
        (Iio 1).indicator (fun y : ℝ => y ^ (m - 1) * y ^ (-a)) := by
      ext y
      exact (indicator_mul_right _ (fun y : ℝ => y ^ (m - 1)) _).symm
    rw [he,IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
    have hb : -1 < ((m - 1 : ℕ) : ℝ) - a := by rw [Nat.cast_sub hm]; push_cast; linarith
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hb).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [sub_eq_add_neg,Real.rpow_add hy.1,Real.rpow_natCast]
  refine ((measurePreserving_add_right volume (offset m)).integrable_comp_of_integrable h).restrict.congr ?_
  have hc : ∀ᵐ y ∂torusVolume m, y ∈ testCell m :=
    ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  filter_upwards [hc] with y hy
  change f ‖y + offset m‖ = _
  rw [← radius_eq hy,show f _ = _ from indicator_of_mem
    (show radius y ∈ Iio 1 from (radius_le y).trans_lt (by norm_num)) _]
  rfl

end

end Shear

end JabinWang
