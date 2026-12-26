import JabinWang.IntegralGronwall

/-!
# Time integration in Section 2.6

The integrated balance is required up to each endpoint. The estimate on
the interaction minus dissipation only has to hold almost everywhere.
-/

namespace JabinWang
open MeasureTheory Set

variable {H I F : ℝ → ℝ} {t β σ σN M K : ℝ} {N : ℕ}

/-- Integrate the fixed-time estimates of Lemmas 3 and 4 in the balance
of Lemma 2, with the coefficient bounds used to pass from (41) to (42). -/
theorem entropy_integral_bound (ht : 0 ≤ t)
    (hH : IntervalIntegrable H volume 0 t) (hI : IntervalIntegrable I volume 0 t)
    (hF : IntervalIntegrable F volume 0 t)
    (hbalance : H t ≤ H 0 + |σ - σN| * (M * (1 + t * (1 + K ^ 2))) +
      ((∫ s in (0 : ℝ)..t, I s) - β * ∫ s in (0 : ℝ)..t, F s))
    (hcontrol : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      I s - β * F s ≤ M * (K + K ^ 2) * (H s + 1 / (N : ℝ))) :
    H t ≤ H 0 + M * (1 + t * (1 + K ^ 2)) * |σ - σN| +
      M * (K + K ^ 2) * ∫ s in (0 : ℝ)..t, (H s + 1 / (N : ℝ)) := by
  have hshift : IntervalIntegrable (fun s => H s + 1 / (N : ℝ)) volume 0 t :=
    hH.add intervalIntegrable_const
  have h := intervalIntegral.integral_mono_ae_restrict ht
    (hI.sub (hF.const_mul β)) (hshift.const_mul (M * (K + K ^ 2))) hcontrol
  rw [intervalIntegral.integral_sub hI (hF.const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  rw [mul_comm |σ - σN|] at hbalance
  exact hbalance.trans (add_le_add_left h _)

/-- The final estimate of Theorem 1 conditional on the time-integrated
balance and the almost-everywhere interaction estimate. -/
theorem theorem1_of_entropy_balance (ht : 0 ≤ t) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hH : IntervalIntegrable H volume 0 t) (hI : IntervalIntegrable I volume 0 t)
    (hF : IntervalIntegrable F volume 0 t)
    (hbalance : ∀ s ∈ Icc 0 t, H s ≤ H 0 + |σ - σN| * (M * (1 + s * (1 + K ^ 2))) +
      ((∫ v in (0 : ℝ)..s, I v) - β * ∫ v in (0 : ℝ)..s, F v))
    (hcontrol : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      I s - β * F s ≤ M * (K + K ^ 2) * (H s + 1 / (N : ℝ))) :
    H t ≤ Real.exp (M * (K + K ^ 2) * t) *
      (H 0 + 1 / N + M * (1 + t * (1 + K ^ 2)) * |σ - σN|) := by
  have h := entropy_gronwall (N := N) (a := M * |σ - σN|)
    (b := M * (1 + K ^ 2) * |σ - σN|) (K := M * (K + K ^ 2))
    ht (by positivity) (by positivity) hH
  have hstep (s : ℝ) (hs : s ∈ Icc 0 t) := by
    have hsub : uIcc 0 s ⊆ uIcc 0 t := by
      rw [uIcc_of_le hs.1, uIcc_of_le ht]
      exact Icc_subset_Icc_right hs.2
    have hst : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hae := ae_mono (Measure.restrict_mono hst (le_refl volume)) hcontrol
    exact entropy_integral_bound hs.1 (hH.mono_set hsub) (hI.mono_set hsub)
      (hF.mono_set hsub) (hbalance s hs) hae
  have ha (s : ℝ) : M * |σ - σN| + M * (1 + K ^ 2) * |σ - σN| * s =
      M * (1 + s * (1 + K ^ 2)) * |σ - σN| := by ring
  simp_rw [ha] at h
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (N : ℝ))).trans (h hstep)

end JabinWang
