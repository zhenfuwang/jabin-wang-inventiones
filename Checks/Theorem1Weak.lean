import JabinWang.Theorem1Weak

/-!
# Weak testing and the diagonal convention

Check the endpoint estimate using the constant tests of a stationary
product law. The single-particle test keeps the full mean-field correction.
-/

namespace JabinWang.Checks
open MeasureTheory Finset JabinWang.InteractionFields

variable {X : Type*} [MeasurableSpace X] {N : ℕ} (μ : Measure X)

/-- Removing the only raw interaction at `N = 1` leaves the negative
of the entire convolution, even though the off-diagonal sum is empty. -/
example (V : X → X → ℝ) (hz : ∀ z, V z z = 0) (x : Fin 1 → X) :
    empiricalRowMean (rowFluctuation μ V) 0 x = -(∫ y, V (x 0) y ∂μ) := by
  rw [empiricalRowMean_offDiagonal μ V hz, show (univ : Finset (Fin 1)).erase 0 = ∅ by decide]
  simp

private def constTest (c : ℝ) : TestData (Fin N → X) ℝ N :=
  ⟨fun _ _ => c, fun _ => 0, fun _ _ => 0⟩

private def constTests : LiouvilleTests X ℝ N 1 :=
  ⟨fun T => ∃ c, T = constTest c, fun _ _ _ _ => 0⟩

private def stationary : ℝ → InteractionFields X 1 := fun _ =>
  ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

private def rest : ReferenceEquation X ℝ :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

private theorem zeroPairing {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (s : ℝ) :
    DensityDivergencePairing ν (fun _ _ => 1) s (fun (_ : Fin N) _ => (0 : ℝ))
      (fun _ _ => 0) 0 := by
  refine WeakDivergencePairing.of_tests (T := ℝ) (A := fun _ => True) (B := 0)
    (grad := fun _ _ _ => 0) (action := fun _ => 0) (φ := fun _ => 1)
    (fun _ => aestronglyMeasurable_const) ?_ ?_ (fun _ => trivial) ?_ ?_ ?_ ?_
  all_goals simp

variable [IsProbabilityMeasure μ]

/-- Constant tests satisfy the weak identity. The zero test approximates
the logarithm of the reference law, identically zero at all times. -/
private theorem stationaryStep (N : ℕ) (s : ℝ) :
    WeakLiouvilleStep μ (fun _ _ => 1) (fun _ _ => 1)
      (fun (_ : Fin N) _ => (0 : ℝ)) (fun _ : Fin 1 => 1) stationary rest constTests 1 1 s 0 := by
  have he : empiricalPotential (N := N) (fun _ : Fin 1 => (1 : ℝ)) (stationary (X := X)) =
      fun _ _ => 0 := by
    funext i z
    simp [empiricalPotential, empiricalRowMean, stationary]
  have hm : meanPotential (N := N) μ (fun _ _ => 1) stationary (fun _ : Fin 1 => (1 : ℝ)) =
      fun _ _ => 0 := by
    funext i z
    simp [meanPotential, stationary]
  have hv : referenceScore (N := N) (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => 1)
      (stationary (X := X)) = fun _ _ => 0 := by
    funext i z
    simp [referenceScore, stationary]
  have hsum : liftSum (X := X) N (fun _ _ => 0) = fun _ => 0 := by
    funext z
    simp [liftSum]
  have hratio : liftRatio (X := X) N (fun _ _ => 1) (fun _ _ => 0) = fun _ => 0 := by
    funext z
    simp [liftRatio]
  have hh (i : Fin N) (k : Fin (1 * 1)) : logHessian (fun _ _ => 1) (stationary (X := X))
      (fun _ : Fin 1 => (1 : ℝ)) i k = fun _ => 0 := by
    funext z
    simp [logHessian, stationary]
  constructor
  · simp
  · exact fun _ => MemLp.zero
  · rw [he]
    exact fun _ => MemLp.zero
  · rw [hm]
    exact fun _ => MemLp.zero
  · exact fun _ => MemLp.zero
  · intro i k
    have hz : matrixFluctuation (N := N) μ (fun _ _ => 1) stationary i k = fun _ => 0 := by
      funext z
      simp [matrixFluctuation, empiricalRowMean, rowFluctuation, stationary]
    rw [hz]
    exact aestronglyMeasurable_const
  · simp [rest, hsum]
  · simp [rest, hsum]
  · simp [rest, stationary]
  · simp [rest]
  · rintro T ⟨c, rfl⟩
    simp [weakPairing, liouvilleDrift, constTest, scoreCross, weightedTestDerivative,
      constTests, matrixAction]
  · refine ⟨fun _ => constTest 0, fun _ => ⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro q _
      simp only [constTest, productDensity, prod_const_one, Real.log_one, mul_zero]
      exact LpApproximation.const MemLp.zero
    · simp only [constTest, rest, hratio]
      exact LpApproximation.const MemLp.zero
    · intro i
      rw [hv]
      exact LpApproximation.const MemLp.zero
    · intro i k
      rw [hh]
      exact LpApproximation.const MemLp.zero
  · rw [he]
    exact zeroPairing _ _
  · rw [hm]
    simp only [liftSum, rest, sum_const_zero, integral_zero]
    exact zeroPairing _ _
  · rintro T ⟨c, rfl⟩
    simp [testTrace, constTests, scoreCross]
  · simp [logPairing, scoreEnergy, liftSum, rest]

/-- All weak input conditions imply the entropy bound at equal diffusivities
with zero interaction for every positive particle count. -/
example (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    particleEntropy μ (fun _ : Fin N → X => 1) (fun _ => 1) ≤ 1 / (N : ℝ) := by
  have he : Orthonormal ℝ (fun _ : Fin 1 => (1 : ℝ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [Subsingleton.elim i j]
  have hP (s : ℝ) : (stationary s).Bounds μ 0 0 0 := by
    constructor
    · exact fun _ => measurable_const
    · simp [stationary]
    · exact fun _ => measurable_const
    · simp [stationary]
    · simp [stationary]
    · exact fun _ => measurable_const
    · simp only [stationary, abs_zero, sum_const_zero]
      exact fun _ _ => ⟨MemLp.zero, by simp⟩
    · simp [stationary]
  have h := theorem1_of_weak_testing (ν := μ) (ρ := fun _ _ => 1) (r := fun _ _ => 1)
    (u := fun _ _ => 0) (P := stationary) (R := rest) (T := constTests) (δ := fun _ => 0)
    (β := 1) (σN := 1) (σ := 1) (c := 1) (K := 0) (G := 0) (D := 0) (E₀ := 0) (A := 0)
    hN ht zero_lt_one le_rfl le_rfl le_rfl le_rfl zero_lt_one le_rfl he
    measurable_const (fun _ _ => zero_le_one) (by simp) (by simp [measurable_const])
    (by simp [logPairing]) (fun s _ => hP s) intervalIntegrable_const
    (by simp [rest]) (fun s _ => stationaryStep μ N s)
  have hzero : particleEntropy μ (fun _ : Fin N → X => 1) (fun _ => 1) = 0 := by
    simp [particleEntropy, normalizedRelativeEntropy, productDensity]
  rw [hzero] at h ⊢
  simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, zero_mul, Real.exp_zero,
    one_mul, zero_add, sub_self, abs_zero] using h

end JabinWang.Checks
