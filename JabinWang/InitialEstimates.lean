import JabinWang.InitialFamily

/-!
# Closed-interval entropy and marginal estimates in terms of the initial densities
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}

namespace InitialFamily

variable {Regular : (ℝ → Cell d → ℝ) → Prop}
variable (h : InitialFamily p ρ r v e F f κ T σ c τ Regular)
include h

theorem initial_law (hn : 0 < N) : ρ N 0 =ᵐ[Measure.pi fun _ => torusVolume d] p N :=
  (h.solution N hn).choose_spec.initial_law

theorem initialKL (hn : 0 < N) :
    particleKL (torusVolume d) (ρ N 0) (r 0) = particleKL (torusVolume d) (p N) (r 0) :=
  particleKL_congr (h.initial_law hn) (ae_eq_refl _)

theorem initialKL_finite (hn : 0 < N) : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞ := by
  have hw := (h.solution N hn).choose_spec
  exact (h.initial_kl h.time.le hn hw.toProbabilityData).1.mpr
    ((densityKL_congr (h.initial_law hn) (ae_eq_refl _)).trans_ne (h.finite N hn))

theorem symmetric (hn : 0 < N) (he : ExchangeableDensity (torusVolume d) (p N)) :
    ExchangeableOn (ρ N) T :=
  (ae_restrict_mem measurableSet_Icc).mono fun s hs =>
    (h.solution N hn).choose_spec.symmetric he s hs

theorem compare (hn : 0 < N) :
    intervalKL (ρ N) v T = essentialKL (ρ N) r T ∧
    ∀ k, intervalMarginalError k (ρ N) v T = essentialMarginalError k (ρ N) r T :=
  h.suprema hn (h.initialKL_finite hn)

theorem quadratic_bound (hn : 0 < N) (hθ : 0 < θ) (hτ : θ ≤ τ N) :
    let G := FirstOrder.size r T
    let H := (particleKL (torusVolume d) (p N) (r 0)).toReal
    intervalKL (ρ N) v T ≤ ENNReal.ofReal (shiftedUpper N H (FirstOrder.quadraticGrowth κ θ c G)
      (viscosityRate σ (τ N) (d * (G / c))) T) := by
  have hu := (h.law N hn).quadratic.intervalKL_le hn hθ hτ (h.initialKL_finite hn)
  dsimp only at hu
  rwa [h.initialKL hn] at hu

theorem marginal (hn : 0 < N) (he : ExchangeableDensity (torusVolume d) (p N))
    {k : ℕ} (hk : 0 < k) :
    intervalMarginalError k (ρ N) v T ≤ (2 * k * intervalKL (ρ N) v T) ^ (1 / 2 : ℝ) :=
  h.marginal_bound hn (h.initialKL_finite hn) (h.symmetric hn he) hk

/-- A squared diffusivity error of order 1/N suffices in (13). -/
theorem rate {H S : ℝ} (hn : 0 < N) (hθ : 0 < θ) (hτ : θ ≤ τ N) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hi : particleKL (torusVolume d) (p N) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : (σ - τ N) ^ 2 ≤ S / N) :
    let G := FirstOrder.size r T
    let A := FirstOrder.quadraticGrowth κ θ c G
    let C := quadraticRateConstant H S A (d * (G / c)) θ T
    intervalKL (ρ N) v T ≤ ENNReal.ofReal (C / N) ∧
      (ExchangeableDensity (torusVolume d) (p N) → ∀ k, 0 < k →
        intervalMarginalError k (ρ N) v T ≤ ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N)) := by
  intro G A C
  have hC : 0 ≤ C := quadraticRateConstant_nonneg hH hS
    (FirstOrder.quadraticGrowth_nonneg _ hθ _ _) hθ h.time.le
  have hu := (h.law N hn).quadratic.rate hn h.time.le hθ hτ hH ((h.initialKL hn).trans_le hi) hdiff
  exact ⟨hu,fun he => h.marginal_rate hn (h.initialKL_finite hn) (h.symmetric hn he) hC hu⟩

end InitialFamily

end JabinWang
