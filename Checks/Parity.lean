import JabinWang.CoordinatePrimitive
import JabinWang.TensorMarginal
import JabinWang.DensityKL

/-!
# A correlated exchangeable density with a vacuum

The particles have an even number of first coordinates outside the
left half cell. The density takes only the values zero and two.
-/

namespace JabinWang.Checks.Parity
open MeasureTheory Set
open scoped ENNReal

variable {N : ℕ}

def half : Set (Cell 2) := {x | x 0 ∈ Ico 0 (1/2)}

theorem half_measurable : MeasurableSet half :=
  (measurable_pi_apply 0) measurableSet_Ico

theorem half_volume : (torusVolume 2).real half = 1 / 2 := by
  have hm := (torus_projection (0 : Fin 2)).measure_preimage
    (measurableSet_Ico (a := (0 : ℝ)) (b := 1/2)).nullMeasurableSet
  unfold Measure.real
  rw [show torusVolume 2 half = _ from hm, Measure.restrict_apply measurableSet_Ico,
    inter_eq_self_of_subset_left (Ico_subset_Ico_right (by norm_num : (1 : ℝ)/2 ≤ 1)),
    Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num), sub_zero]

noncomputable def spin (x : Cell 2) := 2 * half.indicator (fun _ => (1 : ℝ)) x - 1

theorem spin_measurable : Measurable spin :=
  (measurable_const.mul (measurable_const.indicator half_measurable)).sub measurable_const

theorem spin_sq (x : Cell 2) : spin x ^ 2 = 1 := by
  by_cases hx : x ∈ half <;> norm_num [spin,hx]

theorem spin_centered : (∫ x, spin x ∂torusVolume 2) = 0 := by
  have hi : Integrable (half.indicator fun _ => (1 : ℝ)) (torusVolume 2) :=
    (integrable_const _).indicator half_measurable
  unfold spin
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_indicator half_measurable, setIntegral_const, half_volume]
  norm_num

noncomputable def initial (N : ℕ) (x : Fin N → Cell 2) := 1 + productDensity N spin x

theorem measurable (N : ℕ) : Measurable (initial N) :=
  measurable_const.add (measurable_productDensity N spin_measurable)

theorem alternatives (x : Fin N → Cell 2) : initial N x = 0 ∨ initial N x = 2 := by
  have h : productDensity N spin x ^ 2 = 1 := by
    unfold productDensity
    rw [← Finset.prod_pow]
    simp [spin_sq]
  unfold initial
  rcases sq_eq_one_iff.mp h with he|he
  · right
    rw [he]
    norm_num
  · left
    rw [he, add_neg_cancel]

theorem nonneg (N : ℕ) : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume 2), 0 ≤ initial N x :=
  ae_of_all _ fun x => by rcases alternatives x with h|h <;> norm_num [h]

theorem mass (hN : 0 < N) :
    (∫ x, initial N x ∂Measure.pi (fun _ => torusVolume 2)) = 1 := by
  let m := Measure.pi fun _ : Fin N => torusVolume 2
  have hi : Integrable (productDensity N spin) m := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_productDensity N spin_measurable).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      rcases alternatives x with h|h <;> unfold initial at h <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold initial
  rw [integral_add (integrable_const _) hi]
  unfold productDensity
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin, spin_centered, zero_pow hN.ne']
  simp

/-- Exactly half the volume is vacuum for every positive particle count. -/
theorem vacuum (hN : 0 < N) :
    (Measure.pi fun _ => torusVolume 2).real {x | initial N x = 0} = 1 / 2 := by
  let Z := {x | initial N x = 0}
  let m := Measure.pi fun _ : Fin N => torusVolume 2
  have hZ : MeasurableSet Z := measurableSet_eq_fun (measurable N) measurable_const
  have hi : Integrable (Z.indicator fun _ => (2 : ℝ)) m :=
    (integrable_const _).indicator hZ
  have he : initial N = fun x => 2 - Z.indicator (fun _ => (2 : ℝ)) x := by
    funext x
    rcases alternatives x with h|h
    · simp [show x ∈ Z from h, h]
    simp [show x ∉ Z from h.trans_ne (by norm_num), h]
  have hm := mass hN
  rw [he, integral_sub (integrable_const _) hi, integral_indicator hZ, setIntegral_const,
    integral_const, measureReal_univ_eq_one, one_smul, smul_eq_mul] at hm
  change m.real Z = _
  linarith

theorem exchangeable (N : ℕ) : ExchangeableDensity (torusVolume 2) (initial N) := by
  intro e
  filter_upwards [productDensity_exchangeable (torusVolume 2) spin N e] with x hx
  exact congrArg (1 + ·) hx

theorem entropy (hN : 0 < N) :
    absoluteKL (Measure.pi fun _ => torusVolume 2) (initial N) ≠ ∞ ∧
      (absoluteKL (Measure.pi fun _ => torusVolume 2) (initial N)).toReal = Real.log 2 := by
  have hm := mass hN
  have hi : Integrable (initial N) (Measure.pi fun _ => torusVolume 2) := by
    by_contra hn
    exact (hm.trans_ne one_ne_zero) (integral_undef hn)
  have he (x : Fin N → Cell 2) : initial N x * Real.log (initial N x) =
      initial N x * Real.log 2 := by
    rcases alternatives x with h|h <;> simp [h]
  rw [(absoluteKL_formula (nonneg N) hm).1, (absoluteKL_formula (nonneg N) hm).2]
  simp_rw [he]
  exact ⟨hi.mul_const _, by rw [integral_mul_const, hm, one_mul]⟩

end JabinWang.Checks.Parity
