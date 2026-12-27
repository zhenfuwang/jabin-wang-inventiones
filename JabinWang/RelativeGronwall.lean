import JabinWang.TangentBalance
import JabinWang.IntegralGronwall

/-!
# Exact constant forcing in an integral Grönwall estimate
-/

namespace JabinWang
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology

namespace RelativeFlow

variable {H q : ℝ → ℝ} {t T K D : ℝ}

/-- Integrated amplification of a constant source, including zero growth. -/
noncomputable def response (K t : ℝ) : ℝ :=
  if K = 0 then t else (exp (K * t) - 1) / K

theorem response_nonneg (hK : 0 ≤ K) (ht : 0 ≤ t) : 0 ≤ response K t := by
  unfold response
  split
  · exact ht
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hK ht))) hK

theorem response_le (hK : 0 ≤ K) (t : ℝ) : response K t ≤ exp (K * t) * t := by
  rcases hK.eq_or_lt with he | hp
  · simp [response,← he]
  rw [response,if_neg hp.ne',div_le_iff₀ hp]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(K * t))) (exp_pos (K * t)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith only [h]

private theorem integrated (h : IntegralBalance H q T)
    (hbound : ∀ᵐ s ∂volume.restrict (Icc 0 T), q s ≤ K * H s + D)
    (ht : t ∈ Icc 0 T) :
    H t ≤ H 0 + K * (∫ s in (0 : ℝ)..t, H s) + D * t := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi := ((h.continuous (ht.1.trans ht.2)).mono hsub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hq := h.integrable.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
  have hb := intervalIntegral.integral_mono_ae_restrict ht.1 hq
    ((hi.const_mul K).add (intervalIntegrable_const (c := D)))
    (ae_restrict_of_ae_restrict_of_subset hsub hbound)
  rw [intervalIntegral.integral_add (hi.const_mul K) (intervalIntegrable_const (c := D)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hb
  linarith only [h.increment t ht,hb]

/-- A bound for a scalar balance with an almost everywhere differential
inequality. No pointwise differentiability of the solution is needed. -/
theorem gronwall (h : IntegralBalance H q T) (hK : 0 ≤ K)
    (hbound : ∀ᵐ s ∂volume.restrict (Icc 0 T), q s ≤ K * H s + D)
    (ht : t ∈ Icc 0 T) :
    H t ≤ exp (K * t) * H 0 + response K t * D := by
  rcases hK.eq_or_lt with he|hp
  · simpa [response,← he,mul_comm D t] using integrated h hbound ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc := h.continuous (ht.1.trans ht.2)
  have hi := ((hc.mono hsub).add (continuousOn_const (c := D / K))).intervalIntegrable_of_Icc (μ := volume) ht.1
  have he : H t + D / K ≤ exp (K * t) * (H 0 + D / K) := by
    apply integral_gronwall ht.1 hK hi
    intro s hs
    have hi' := (hc.mono (Icc_subset_Icc_right (hsub hs).2)).intervalIntegrable_of_Icc (μ := volume) hs.1
    rw [intervalIntegral.integral_add hi' intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have h' := integrated h hbound (hsub hs)
    have hD : K * (s * (D / K)) = D * s := by field_simp
    linarith only [h',hD]
  rw [response,if_neg hp.ne']
  field_simp at he ⊢
  linarith only [he]

end RelativeFlow

end JabinWang
