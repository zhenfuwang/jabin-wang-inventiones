import JabinWang.Theorem1Uniform
import JabinWang.EntropyRate

/-!
# Entropy convergence and rate for a sequence of particle systems

Neither statement uses exchangeability. The hypotheses concern only
the initial laws and the difference of the diffusivities, once the
equations and Definition 2 hold for each positive particle count.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Simultaneous choices on a fixed time interval. Index zero is unused. -/
structure EntropyFamily (ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
    (r v : ℝ → Cell d → ℝ) (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (t σ c : ℝ) (τ : ℕ → ℝ) : Prop
    extends ReferenceVersion r v t c where
  particle : ∀ N, 0 < N → ParticleVersion (ρ N) (q N) t
  solution : ∀ N, 0 < N → ∃ w, CompactEntropySolution (ρ N) w e F f κ (τ N) t ∧
    ClosedEntropySolution (q N) w e F f κ (τ N) t
  estimate : ∀ N, 0 < N → UniformEstimate (ρ N) (q N) r v κ f t σ (τ N) c

variable {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ c H S D : ℝ} {τ : ℕ → ℝ} {P : Set ℝ}

theorem UniformTheorem1.family (h : UniformTheorem1 r v e F f κ t σ c P)
    (hτ : ∀ N, 0 < N → σ ≤ τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t) :
    ∃ q, EntropyFamily ρ q r v e F f κ t σ c τ := by
  have he (N : ℕ) : ∃ p, 0 < N → ParticleVersion (ρ N) p t ∧
      (∃ w, CompactEntropySolution (ρ N) w e F f κ (τ N) t ∧
        ClosedEntropySolution p w e F f κ (τ N) t) ∧
      UniformEstimate (ρ N) p r v κ f t σ (τ N) c := by
    by_cases hn : 0 < N
    · obtain ⟨p, w, hp, hw, hc, hu, _⟩ := h.estimate hn (hτ N hn) (hsol N hn)
      exact ⟨p, fun _ => ⟨hp, ⟨w, hw, hc⟩, hu⟩⟩
    · exact ⟨ρ N, fun hN => (hn hN).elim⟩
  choose q hq using he
  exact ⟨q, h.toReferenceVersion, fun N hn => (hq N hn).1, fun N hn => (hq N hn).2.1,
    fun N hn => (hq N hn).2.2⟩

namespace EntropyFamily

theorem compare (h : EntropyFamily ρ q r v e F f κ t σ c τ) (N) (hn : 0 < N) :
    essentialKL (ρ N) r t ≤ intervalKL (q N) v t :=
  essentialKL_le_intervalKL h.toReferenceVersion (h.particle N hn)

/-- The entropy conclusion in Corollary 1. The selected laws converge
uniformly all the way to the terminal time. -/
theorem tendsto (h : EntropyFamily ρ q r v e F f κ t σ c τ)
    (hσ : 0 < σ) (hτ : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    Tendsto (fun N => intervalKL (q N) v t) atTop (𝓝 0) ∧
    Tendsto (fun N => essentialKL (ρ N) r t) atTop (𝓝 0) := by
  let M := FirstOrder.uniformCoefficient d σ 1 (divergenceSize f) c (FirstOrder.size r t)
  have hb := tendsto_entropyUpperBound h0 hτ M (kernelNorm κ) t
  have he : ∀ᶠ N in atTop, intervalKL (q N) v t ≤ ENNReal.ofReal
      (entropyUpperBound N (particleKL (torusVolume d) (ρ N 0) (r 0)).toReal M
        (kernelNorm κ) σ (τ N) t) := by
    filter_upwards [eventually_gt_atTop 0, h0.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr zero_lt_one))] with N hn hi
    exact (h.estimate N hn).intervalKL_le hσ zero_le_one hi.le
      (FirstOrder.divergenceCost_le f _ _) le_rfl
  have hu : Tendsto (fun N => intervalKL (q N) v t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le _) he
  exact ⟨hu, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ((eventually_gt_atTop 0).mono h.compare)⟩

/-- An explicit inverse particle count rate. For equal diffusivities one
may use D = 0 even when the external divergence is nonzero. -/
theorem rate (h : EntropyFamily ρ q r v e F f κ t σ c τ)
    (ht : 0 ≤ t) (hσ : 0 < σ) (hH : 0 ≤ H)
    (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hτ : ∀ N, 0 < N → |σ - τ N| ≤ S / N)
    (hD : ∀ N, 0 < N → divergenceCost σ (τ N) (divergenceSize f) ≤ D) :
    let M := FirstOrder.uniformCoefficient d σ H D c (FirstOrder.size r t)
    let C := entropyRateConstant H S M (kernelNorm κ) t
    ∀ N, 0 < N → essentialKL (ρ N) r t ≤ intervalKL (q N) v t ∧
      intervalKL (q N) v t ≤ ENNReal.ofReal (C / N) := by
  intro M C N hn
  exact ⟨h.compare N hn, (h.estimate N hn).rate hn ht hσ hH (h0 N hn) (hτ N hn)
    (hD N hn) le_rfl⟩

end EntropyFamily
end JabinWang
