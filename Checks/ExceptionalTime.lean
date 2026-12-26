import JabinWang.Theorem1AE

/-!
# Exceptional time checks

Changing a single endpoint preserves the integral comparison and its
almost-everywhere consequence. A pointwise estimate needs a trace condition.
-/

namespace JabinWang.Checks
open MeasureTheory Set

/-- The shifted entropy estimate holds almost everywhere but fails at time one. -/
example :
    let H : ℝ → ℝ := fun s => if s = 1 then 2 else 0
    (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), H s + 1 ≤ H 0 + 1) ∧
      ¬ H 1 + 1 ≤ H 0 + 1 := by
  intro H
  have hz : ∀ᵐ s ∂(volume : Measure ℝ), H s = 0 := by
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by simp [ae_iff]
    filter_upwards [hne] with s hs
    simp [H, hs]
  have hi : IntervalIntegrable H volume 0 1 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae <|
      ae_restrict_of_ae (hz.mono fun _ hs => hs.symm)
  have h := entropy_gronwall_ae (N := 1) (a := 0) (b := 0) (K := 0)
    zero_le_one le_rfl le_rfl hi
  constructor
  · simp only [Nat.cast_one, div_one, zero_mul, add_zero, Real.exp_zero, one_mul] at h
    apply h
    filter_upwards [ae_restrict_of_ae hz] with s hs
    simp [hs, H]
  · norm_num [H]

/-- The continuous time dependence in Theorem 1 permits evaluation at the
right endpoint whenever the entropy has a lower semicontinuous trace. -/
example {H : ℝ → ℝ} {N : ℕ} {M K σ σN t : ℝ} (ht : 0 < t)
    (hH : LowerSemicontinuousOn H (Icc 0 t))
    (h : ∀ᵐ s ∂volume.restrict (Icc 0 t), H s ≤ entropyUpperBound N (H 0) M K σ σN s) :
    H t ≤ entropyUpperBound N (H 0) M K σ σN t := by
  exact le_of_ae_le_Icc ht hH (by unfold entropyUpperBound; fun_prop) h t
    (right_mem_Icc.mpr ht.le)

/-- At zero duration even a contradictory property holds almost everywhere. -/
example : ∀ᵐ _s ∂volume.restrict (Icc (0 : ℝ) 0), False := by
  simp

end JabinWang.Checks
