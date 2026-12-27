import JabinWang.Simultaneous
import JabinWang.GrowingMarginals

/-!
# A common choice for all entropy and marginal bounds

For each positive particle count the same laws can be used with the
linear and quadratic estimates. The selection is made before specifying
an order of marginal, a rate of convergence, or a symmetry hypothesis.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A common reference representative with one selected law for each
positive particle count. The regularity predicate distinguishes the
original hypotheses from the first-order variant. -/
structure SelectedFamily (ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
    (r v : ℝ → Cell d → ℝ) (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (t σ c : ℝ) (τ : ℕ → ℝ)
    (Regular : (ℝ → Cell d → ℝ) → Prop := fun p => TorusReference p t c) : Prop
    extends ReferenceVersion r v t c where
  time : 0 < t
  diffusion : 0 < σ
  regularity : Regular v
  equation : SpaceTimeFluxEquation κ F v e σ t
  law : ∀ N, 0 < N → SelectedLaw (ρ N) (q N) r v e F f κ t σ (τ N) c

variable {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t s σ c C : ℝ} {τ : ℕ → ℝ}

theorem theorem1_family
    (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t) :
    ∃ v q, SelectedFamily ρ q r v e F f κ t σ c τ := by
  obtain ⟨v, hv, hreg, heqv, he⟩ :=
    theorem1_simultaneous ht hσ hc e hk hd hF hr (referenceExponent_mem d) heq
  have hex (N : ℕ) : ∃ p, 0 < N → SelectedLaw (ρ N) p r v e F f κ t σ (τ N) c := by
    by_cases hn : 0 < N
    · obtain ⟨p, hp⟩ := he hn (hτ N hn) (hsol N hn)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨ρ N, fun h => (hn h).elim⟩
  choose q hq using hex
  exact ⟨v, q, hv, ht, hσ, hreg, heqv, hq⟩

namespace SelectedFamily

variable {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : SelectedFamily ρ q r v e F f κ t σ c τ Regular)
include h

theorem entropyFamily (hτ : ∀ N, 0 < N → σ ≤ τ N) :
    EntropyFamily ρ q r v e F f κ t σ c τ :=
  ⟨h.toReferenceVersion, fun N hn => (h.law N hn).toParticleVersion,
    fun N hn => (h.law N hn).equation, fun N hn => ((h.law N hn).original (hτ N hn)).1⟩

theorem suprema (hn : 0 < N) (h0 : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞) :
    intervalKL (q N) v t = essentialKL (ρ N) r t ∧ ∀ k,
    intervalMarginalError k (q N) v t = essentialMarginalError k (ρ N) r t :=
  (h.law N hn).suprema h.time hn h.toReferenceVersion h0

theorem exchangeable (hn : 0 < N) (h0 : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞)
    (he : ExchangeableOn (ρ N) t) (hs : s ∈ Icc 0 t) :
    ExchangeableDensity (torusVolume d) (q N s) :=
  ((h.law N hn).traces h0).exchangeable he hs

/-- Equation (12) holds even at the two endpoints, for every selection. -/
theorem marginalKL (hn : 0 < N) (h0 : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞)
    (he : ExchangeableOn (ρ N) t) (hs : s ∈ Icc 0 t) {k : ℕ} (hk : 0 < k) (a : Fin k ↪ Fin N) :
    particleKL (torusVolume d) (marginalDensity (torusVolume d) a (q N s)) (v s) ≤
      particleKL (torusVolume d) (q N s) (v s) := by
  have ht := (h.law N hn).traces h0
  exact (h.exchangeable hn h0 he hs).marginalKL_le hk a (ae_of_all _ (ht.nonneg s))
    (ht.mass s hs) ht.measurable.of_uncurry_left (h.pos hs) (h.measurable hs) (h.density s hs).2

theorem marginal_bound (hn : 0 < N)
    (h0 : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞) (he : ExchangeableOn (ρ N) t)
    {k : ℕ} (hk : 0 < k) :
    intervalMarginalError k (q N) v t ≤ (2 * k * intervalKL (q N) v t) ^ (1 / 2 : ℝ) := by
  obtain ⟨_, hw, _⟩ := (h.law N hn).equation
  obtain ⟨hkl, herr⟩ := h.suprema hn h0
  rw [hkl, herr]
  exact essentialMarginalError_bound hk hw.toProbabilityData h.toReferenceVersion he

theorem marginal_rate (hn : 0 < N)
    (h0 : particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞) (he : ExchangeableOn (ρ N) t)
    (hC : 0 ≤ C) (hu : intervalKL (q N) v t ≤ ENNReal.ofReal (C / N)) (k : ℕ) (hk : 0 < k) :
    intervalMarginalError k (q N) v t ≤ ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N) :=
  (h.marginal_bound hn h0 he hk).trans ((ENNReal.rpow_le_rpow
    (mul_le_mul_of_nonneg_left hu (by positivity)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
      (marginalError_rate_constant k N hC))

end SelectedFamily
end JabinWang
