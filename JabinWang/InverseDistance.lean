import JabinWang.TorusLaw
import JabinWang.Proposition2

/-!
# Inverse-distance interactions after Proposition 2

The maximum metric on the flat torus makes the volume estimate a
product of circle estimates. The pointwise assumption is stated as
a product bound, so it imposes no prescribed value at the pole.
-/

namespace JabinWang
open MeasureTheory Set Real Filter
open scoped ENNReal

variable {d : ℕ} {C r : ℝ} {f : Cell d → ℝ} {K : Fin d → Cell d → ℝ}

private theorem circle_near {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (h : ‖(x : UnitAddCircle)‖ ≤ r) : x ∈ Icc 0 r ∪ Icc (1 - r) 1 := by
  rw [UnitAddCircle.norm_eq] at h
  rcases lt_or_ge x (1 / 2) with h₁ | h₁
  · have he : round x = 0 := round_eq_zero_iff.mpr ⟨by linarith [hx.1], h₁⟩
    rw [he, Int.cast_zero, sub_zero, abs_of_nonneg hx.1] at h
    exact Or.inl ⟨hx.1, h⟩
  have he : round x = 1 := by
    have hz : round (x - 1) = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith [hx.2]⟩
    rwa [round_sub_one, sub_eq_zero] at hz
  rw [he, Int.cast_one, abs_of_neg (sub_neg.mpr hx.2)] at h
  exact Or.inr ⟨by linarith, hx.2.le⟩

theorem torusBall_volume_le (d : ℕ) (hr : 0 ≤ r) :
    torusVolume d {x | ‖torusPoint x‖ ≤ r} ≤ ENNReal.ofReal ((2 * r) ^ d) := by
  let S := Icc (0 : ℝ) r ∪ Icc (1 - r) 1
  let V := univ.pi fun _ : Fin d => S
  have hm : torusVolume d {x | ‖torusPoint x‖ ≤ r} ≤ torusVolume d V := by
    apply measure_mono_ae
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin d =>
      (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1)))] with x hx
    exact fun h j _ => circle_near (hx j trivial) ((norm_le_pi_norm (torusPoint x) j).trans h)
  have hs : volume S ≤ ENNReal.ofReal (2 * r) := by
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel, two_mul,
      ENNReal.ofReal_add hr hr]
  refine hm.trans ((Measure.restrict_le_self V).trans ?_)
  rw [show V = univ.pi (fun _ : Fin d => S) from rfl, volume_pi_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left' hs _

theorem LorentzBound.of_inverseDistance (hC : 0 < C) (hf : Measurable f)
    (hb : ∀ᵐ x ∂torusVolume d, |f x| * ‖torusPoint x‖ ≤ C) :
    LorentzBound (torusVolume d) d f (2 * C) := by
  refine ⟨by positivity, hf, fun t ht => ?_⟩
  have he : torusVolume d {x | t ≤ |f x|} ≤ torusVolume d {x | ‖torusPoint x‖ ≤ C / t} := by
    apply measure_mono_ae
    filter_upwards [hb] with x hx
    intro h
    exact (le_div_iff₀ ht).mpr ((mul_comm _ t).le.trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans hx))
  have hh := he.trans (torusBall_volume_le d (div_nonneg hC.le ht.le))
  rw [← mul_div_assoc] at hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hh).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem proposition2_inverseDistance (hd : 1 < d) (hC : 0 < C) (hm : ∀ i, Measurable (K i))
    (hb : ∀ i, ∀ᵐ x ∂torusVolume d, |K i x| * ‖torusPoint x‖ ≤ C)
    (hz : ∀ i, (∫ x, K i x ∂torusVolume d) = 0) : NegSobolev (functionKernel K) :=
  proposition2 hd (fun i => LorentzBound.of_inverseDistance hC (hm i) (hb i)) hz

end JabinWang
