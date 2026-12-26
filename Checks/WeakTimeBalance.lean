import JabinWang.WeakTimeBalance

/-!
# A time-dependent pairing with nonzero source
-/

namespace JabinWang.Checks
open MeasureTheory Set

/-- A unit source gives linear growth from an arbitrary initial value.
Check the sign and the boundary term against every smooth time test. -/
example (c t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), (s + c) - (0 + c) = s := by
  have h : WeakTimeBalance (fun q => q + c) (fun s => s) t := by
    refine ⟨(continuous_id'.add continuous_const).intervalIntegrable _ _,
      fun _ => 1, intervalIntegrable_const, ?_, ?_⟩
    · simp [intervalIntegral.integral_const]
    intro η hη hz
    have hd := (contDiff_infty_iff_deriv.mp hη).2.continuous
    have hi := hη.continuous.intervalIntegrable (μ := volume) 0 t
    have hj := (continuous_id'.mul hd).intervalIntegrable (μ := volume) 0 t
    have hprod (x : ℝ) (_ : x ∈ uIcc 0 t) :
        HasDerivAt (fun s => s * η s) (η x + x * deriv η x) x := by
      simpa using (hasDerivAt_id' x).fun_mul ((hη.differentiable (by simp) x).hasDerivAt)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi.add hj)
    change (∫ x in (0 : ℝ)..t, η x + x * deriv η x) = _ at he
    rw [intervalIntegral.integral_add hi hj, hz, mul_zero, zero_mul, sub_zero] at he
    simp only [zero_add, add_sub_cancel_right, one_mul]
    linarith
  exact h.endpoints ht

end JabinWang.Checks
