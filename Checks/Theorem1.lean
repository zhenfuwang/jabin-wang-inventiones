import JabinWang.Theorem1

/-!
# Checks for the relative entropy estimate

The examples include atoms, zero density, self-interactions, and the
equal-diffusivity case of the conditional theorem.
-/

namespace JabinWang.Checks
open MeasureTheory

/-- A point mass against the uniform law on the binary cube has total
entropy `N log 2`. Equation (11) gives `log 2` for every positive `N`. -/
example {N : ℕ} (hN : 0 < N) (z : Fin N → Bool) :
    particleEntropy Measure.count (fun x => if x = z then 1 else 0)
      (fun _ => 1 / 2) = Real.log 2 := by
  let ρ (x : Fin N → Bool) : ℝ := if x = z then 1 else 0
  have h (x : Fin N → Bool) :
      ρ x * Real.log (ρ x / productDensity N (fun _ => 1 / 2) x) =
        ({z} : Set (Fin N → Bool)).indicator (fun _ => (N : ℝ) * Real.log 2) x := by
    by_cases hx : x = z
    · simp [ρ, hx, productDensity, Real.log_pow]
    · simp [ρ, hx]
  change (∫ x, ρ x * Real.log (ρ x / productDensity N (fun _ => 1 / 2) x)
    ∂(Measure.pi fun _ => Measure.count)) / N = Real.log 2
  simp_rw [h]
  rw [integral_indicator_const _ (measurableSet_singleton _), Measure.real,
    ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The zero kernel does not require a strictly positive tilt denominator. -/
example {N : ℕ} (hN : 0 < N) {f : (Fin N → X) → ℝ}
    (hf : FiniteEntropyDensity (Measure.pi fun _ => μ) f) :
    |pairAverage μ f (fun _ _ => 0)| ≤ 0 := by
  have hp : LpGrowth μ (fun _ => 0) 0 := by
    intro n _
    exact ⟨memLp_const _, by simp⟩
  simpa only [mul_zero, zero_mul] using
    abs_pairAverage_le_of_growth (φ := fun _ _ => 0) hf hN measurable_const
      (by simp [DoubleCentered]) (fun _ => le_rfl)
      (ae_of_all _ fun _ _ => by simp) hp le_rfl

private noncomputable def zeroSplit (ν : Measure X) : InteractionSplit ν where
  m := 0
  V := fun _ _ _ => 0
  B := 0
  a := 0
  φ := fun _ _ => 0
  g := fun _ => 0
  D := 0
  V_meas := fun _ => measurable_const
  B_nonneg := le_rfl
  V_bound := by simp
  a_nonneg := le_rfl
  φ_meas := measurable_const
  centered := by simp [DoubleCentered]
  g_nonneg := fun _ => le_rfl
  envelope := ae_of_all _ fun _ _ => by simp
  growth := fun _ _ => ⟨MemLp.zero, by simp⟩
  D_nonneg := le_rfl

/-- Check all hypotheses together for a stationary product law, equal
positive diffusivities, and vanishing interaction. The estimate applies
at every nonnegative time, including the initial time. -/
example {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    particleEntropy μ (fun _ : Fin N → X => 1) (fun _ => 1) ≤ 1 / (N : ℝ) := by
  let ρ := fun (_ : ℝ) (_ : Fin N → X) => (1 : ℝ)
  let r := fun (_ : ℝ) (_ : X) => (1 : ℝ)
  let u := fun (_ : Fin N) (_ : ℝ × (Fin N → X)) => (0 : ℝ)
  have hzero (s : ℝ) : particleEntropy μ (ρ s) (r s) = 0 := by
    simp [particleEntropy, normalizedRelativeEntropy, productDensity, ρ, r]
  have h := theorem1_of_weak_identities (ν := μ) (ρ := ρ) (r := r) (u := u) (v := u)
    (σ := 1) (σN := 1) (β := 1) (M := 1) (K := 0) (I := fun _ => 0) (F := fun _ => 0)
    hN ht zero_lt_one le_rfl zero_le_one le_rfl
    (by simp_rw [hzero]; exact intervalIntegrable_const)
    intervalIntegrable_const intervalIntegrable_const
    (by simp [ρ]) (by simp [r, measurable_const])
  have hstep (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      EntropyStep (Measure.pi fun _ => μ) ρ (fun w => productDensity N (r w))
        u u (fun _ => 0) (fun _ => 0) 1 1 s (1 * (1 + s * (1 + 0 ^ 2))) := by
    constructor
    · constructor <;> simp [ρ, r, productDensity]
    · exact fun _ => MemLp.zero
    · exact fun _ => MemLp.zero
    · simp [scoreEnergy, u]
      linarith [hs.1]
    · simp [scoreEnergy]
    · exact ⟨0, 0, 0, 0, 0, by
        simp [logPairing, productDensity, scoreEnergy, scoreCross, ρ, r, u]⟩
  have hbound := h hstep (ae_of_all _ fun s => by
    let P := zeroSplit (μ.withDensity fun x => ENNReal.ofReal (r s x))
    refine ⟨le_rfl, P, P, ?_⟩
    simp [P, zeroSplit, InteractionSplit.remainder, InteractionSplit.coefficient,
      pairAverage, meanInteraction, pairSum])
  rw [hzero 0] at hbound ⊢
  simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, zero_mul, Real.exp_zero,
    one_mul, zero_add, sub_self, abs_zero] using hbound

end JabinWang.Checks
