import JabinWang.Diffusion
import JabinWang.EntropyDensities

/-!
# From the weak entropy identities to the relative entropy balance

The endpoint densities are relative to the same spatial measure `ν`. The
score measure `μ` in `Diffusion` represents the particle law integrated in
time. This file assumes the entropy inequality (8) and the weak test identity
obtained using (28). Proving these inputs for an entropy solution requires
the distributional equation and admissibility of the logarithmic test.
-/

namespace JabinWang

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {ρ r : X → ℝ} {N : ℕ}

/-- The integral of the log density `r` against `ρ`, with no minus sign or normalization. -/
noncomputable def logPairing (ν : Measure X) (ρ r : X → ℝ) : ℝ :=
  ∫ x, ρ x * Real.log (r x) ∂ν

/-- Finite logarithmic pairings at one time, allowing a zero reference density
where the particle density also vanishes. No mass normalization is needed. -/
structure EntropyEndpoint (ν : Measure X) (ρ r : X → ℝ) : Prop where
  nonneg : ∀ᵐ x ∂ν, 0 ≤ ρ x
  reference_nonneg : ∀ᵐ x ∂ν, 0 ≤ r x
  support : ∀ᵐ x ∂ν, r x = 0 → ρ x = 0
  entropy : Integrable (fun x => ρ x * Real.log (ρ x)) ν
  test : Integrable (fun x => ρ x * Real.log (r x)) ν

theorem EntropyEndpoint.log_ratio (h : EntropyEndpoint ν ρ r) :
    ∀ᵐ x ∂ν, ρ x * Real.log (ρ x / r x) =
      ρ x * Real.log (ρ x) - ρ x * Real.log (r x) := by
  filter_upwards [h.nonneg, h.reference_nonneg, h.support] with x hx hy hs
  rcases hx.eq_or_lt with hz | hp
  · simp [← hz]
  · have hr : 0 < r x := hy.lt_of_ne (fun he => hp.ne' (hs he.symm))
    rw [Real.log_div hp.ne' hr.ne', mul_sub]

theorem EntropyEndpoint.integrable_log_ratio (h : EntropyEndpoint ν ρ r) :
    Integrable (fun x => ρ x * Real.log (ρ x / r x)) ν :=
  (h.entropy.sub h.test).congr (h.log_ratio.mono fun _ hx => hx.symm)

/-- Split (11) into the particle entropy and the pairing with the log reference density. -/
theorem normalizedRelativeEntropy_split (h : EntropyEndpoint ν ρ r) :
    normalizedRelativeEntropy N ν ρ r = (logPairing ν ρ ρ - logPairing ν ρ r) / N := by
  unfold normalizedRelativeEntropy logPairing
  rw [← integral_sub h.entropy h.test]
  exact congrArg (· / (N : ℝ)) (integral_congr_ae h.log_ratio)

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Ω} {u v : Fin N → Ω → E} {ρ₀ ρt r₀ rt : X → ℝ}
  {σ σN L divF divEmp divMean force : ℝ}

variable (h₀ : EntropyEndpoint ν ρ₀ r₀) (ht : EntropyEndpoint ν ρt rt)
  (hdiss : logPairing ν ρt ρt + σN * scoreEnergy μ u ≤
    logPairing ν ρ₀ ρ₀ - divF - divEmp / N)
  (htest : logPairing ν ρt rt = logPairing ν ρ₀ r₀ + force / N - divF - divMean / N +
    σ * L - σN * scoreCross μ u v)

include h₀ ht hdiss htest

/-- Equation (29). All drift terms include space-time integration against the
particle law. `divF` is the sum of the external divergences. The remaining
terms are double sums over ordered pairs. `divEmp` and `divMean` are the
empirical and mean-field kernel divergences, with the mean term repeated for
each second index. `force` pairs the empirical minus mean-field kernel with
the reference score. Subtracting the test identity cancels `divF`. -/
theorem weak_entropy_balance :
    normalizedRelativeEntropy N ν ρt rt ≤ normalizedRelativeEntropy N ν ρ₀ r₀ +
      (divMean - divEmp - force) / (N : ℝ) ^ 2 +
      (-σ * L + σN * scoreCross μ u v - σN * scoreEnergy μ u) / N := by
  rw [normalizedRelativeEntropy_split ht, normalizedRelativeEntropy_split h₀,
    sq, ← div_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp only [sub_div]
  linarith only [hdiss, htest]

/-- Lemma 2 at one time, given (8), the test identity after (28), integration
by parts and the normalized score bound from (31). -/
theorem entropy_balance_of_weak_identities {β R : ℝ} (hN : 0 < N)
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (hibp : L = scoreEnergy μ v - scoreCross μ u v) (hσ : β ≤ σN)
    (hbudget : (scoreEnergy μ u + 2 * scoreEnergy μ v) / N ≤ R) :
    normalizedRelativeEntropy N ν ρt rt ≤ normalizedRelativeEntropy N ν ρ₀ r₀ +
      |σ - σN| * R + ((divMean - divEmp - force) / (N : ℝ) ^ 2 -
        β * (scoreEnergy μ (u - v) / N)) :=
  entropy_balance_of_scores hu hv hibp hσ hN (weak_entropy_balance h₀ ht hdiss htest)
    hbudget rfl

end JabinWang
