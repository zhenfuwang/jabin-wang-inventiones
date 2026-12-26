import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral Grönwall inequality

For the final step after (42), the entropy only needs to be integrable in
time. Applying the integral comparison twice gives a differentiable upper
bound on the interior of the interval.
-/

namespace JabinWang
open MeasureTheory Set

private theorem continuous_majorant {u : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hi : IntervalIntegrable u volume 0 t) (A K : ℝ) :
    ContinuousOn (fun s => A + K * ∫ v in (0 : ℝ)..s, u v) (Icc 0 t) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  exact continuousOn_const.add (continuousOn_const.mul hc)

/-- The integral form of Grönwall's inequality used in the proof of Theorem 1.
The comparison holds pointwise, including at the terminal time. -/
theorem integral_gronwall {u : ℝ → ℝ} {t A K : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hi : IntervalIntegrable u volume 0 t)
    (h : ∀ s ∈ Icc 0 t, u s ≤ A + K * ∫ v in (0 : ℝ)..s, u v) :
    u t ≤ Real.exp (K * t) * A := by
  let F (s : ℝ) := A + K * ∫ v in (0 : ℝ)..s, u v
  let G (s : ℝ) := A + K * ∫ v in (0 : ℝ)..s, F v
  have hF : ContinuousOn F (Icc 0 t) := continuous_majorant ht hi A K
  have hFi : IntervalIntegrable F volume 0 t := hF.intervalIntegrable_of_Icc ht
  have hG : ContinuousOn G (Icc 0 t) := continuous_majorant ht hFi A K
  have hsub {s : ℝ} (hs : s ∈ Icc 0 t) : uIcc 0 s ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs.1, uIcc_of_le ht]
    exact Icc_subset_Icc_right hs.2
  -- Integrating u ≤ F gives F ≤ G, so G' = K * F ≤ K * G.
  have hFG (s : ℝ) (hs : s ∈ Icc 0 t) : F s ≤ G s := by
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hK) A
    exact intervalIntegral.integral_mono_on hs.1 (hi.mono_set (hsub hs))
      (hFi.mono_set (hsub hs)) fun v hv => h v (Icc_subset_Icc_right hs.2 hv)
  have hG' (s : ℝ) (hs : s ∈ interior (Icc 0 t)) : HasDerivAt G (K * F s) s := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hFi.mono_set (hsub (interior_subset hs)))
      ((hF.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior s hs)
      (hF.continuousAt (mem_interior_iff_mem_nhds.mp hs))
    exact (hd.const_mul K).const_add A
  have hanti : AntitoneOn (fun s => Real.exp (-(K * s)) * G s) (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun s => Real.exp (-(K * s)) * K * (F s - G s))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hG)
      ?_ ?_
    · intro s hs
      have he : HasDerivAt (fun v => Real.exp (-(K * v))) (Real.exp (-(K * s)) * -K) s := by
        simpa using ((hasDerivAt_id' s).const_mul K).neg.exp
      convert (he.mul (hG' s hs)).hasDerivWithinAt using 1
      ring
    · intro s hs
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hK)
        (sub_nonpos.mpr (hFG s (interior_subset hs)))
  have hend := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hzero : G 0 = A := by simp [G]
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, hzero, Real.exp_neg] at hend
  exact (h t (right_mem_Icc.mpr ht)).trans ((hFG t (right_mem_Icc.mpr ht)).trans
    ((inv_mul_le_iff₀ (Real.exp_pos _)).mp hend))

/-- Application to (42). Shift the entropy by `1 / N` and bound the affine
error at every intermediate time by its value at the terminal time. -/
theorem entropy_gronwall {H : ℝ → ℝ} {N : ℕ} {t a b K : ℝ} (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hK : 0 ≤ K) (hi : IntervalIntegrable H volume 0 t)
    (h : ∀ s ∈ Icc 0 t, H s ≤ H 0 + (a + b * s) +
      K * ∫ v in (0 : ℝ)..s, (H v + 1 / (N : ℝ))) :
    H t + 1 / (N : ℝ) ≤ Real.exp (K * t) * (H 0 + 1 / N + (a + b * t)) := by
  refine integral_gronwall (u := fun v => H v + 1 / (N : ℝ)) ht hK
    (hi.add intervalIntegrable_const) ?_
  intro s hs
  linarith only [h s hs, mul_le_mul_of_nonneg_left hs.2 hb]

end JabinWang
