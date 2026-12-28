import JabinWang.PeriodicExactSolution

/-!
# Theorem 1 with exact entropy balance for resolved particle models
-/

namespace JabinWang

open MeasureTheory Set Existence PeriodicFlow
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ μ ν ξ : ℝ → Config N d → ℝ} {w u : Fin N → SpaceTime N d → E}
  {F G : Cell d → E} {f g : Cell d → ℝ} {κ τ : KernelDistribution d}
  {H K : Fin d → Cell d → ℝ} {A : (Config N d → ℝ) → Prop}
  {T σ σN c : ℝ} {r : ℝ → Cell d → ℝ} {S : Set ℝ}

theorem DissipativeBalance.of_zero {a D g : ℝ → ℝ}
    (h : DissipativeBalance a D g T) (hz : ∀ t ∈ Icc 0 T, D t = 0) :
    IntegralBalance a g T :=
  ⟨h.balance.integrable,fun t ht => by simpa only [hz t ht,add_zero] using h.increment ht⟩

theorem IntegralBalance.normalize {a g : ℝ → ℝ} (hN : 0 < N)
    (h : IntegralBalance (fun t => (N:ℝ) * a t) g T) :
    IntegralBalance a (fun t => g t / N) T := by
  have hn := (Nat.cast_pos.mpr hN : (0:ℝ) < N).ne'
  refine ⟨h.integrable.div_const _,fun t ht => ?_⟩
  rw [intervalIntegral.integral_div,← h.increment t ht,← mul_sub,mul_div_cancel_left₀ _ hn]

/-- The original entropy estimate and the exact integral identity use
a single representative chosen independently of the reference. The
material log derivative and Fisher information have their original
coefficient at every time. -/
theorem theorem1_resolved (hN : 0 < N) (ht : 0 < T) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hm : ObservedModel A e F f κ H K)
    (h₀ : absoluteKL (base N d) (ρ 0) ≠ ∞) (ha : DeterminesEntropy A (ρ 0))
    (hsol : EntropySolution ρ e F f κ σN T) :
    ∃ μ w, EndpointSolution ρ μ w e F f κ σN T ∧
      ExactSolution A ρ μ w e F f κ H K σN T ∧
      IntegralBalance (fun t => logPairing (base N d) (μ t) (μ t))
        (particlePairing μ (absoluteRate (densityScore μ w) e f (kernelVector hk hd) σN)) T ∧
      ∀ {r : ℝ → Cell d → ℝ} {S : Set ℝ} {σ c : ℝ}, 0 < σ → 0 < c →
        TorusReference r T c S → referenceExponent d ∈ S → CompactFluxEquation κ F r e σ T →
        let W := kernelMatrix hk hd
        let U := kernelVector hk hd
        let P := kernelFields W U (canonicalGrad r) (canonicalHess r)
        let R := singularReference F f (divergenceSize f) W U r (splitSource W U F f r P e σ) P e
        (∃ v, ReferenceVersion r v T c ∧ TorusReference v T c S ∧ SpaceTimeFluxEquation κ F v e σ T) ∧
        ∃ M v Q, SobolevReference r v P Q R T c M ∧ ReferenceVersion r v T c ∧
          ∀ z, ReferenceVersion r z T c →
            ReferenceEstimates ρ μ r z κ f T σ σN c ∧
            IntegralBalance (fun s => particleEntropy (torusVolume d) (μ s) (z s))
              (fun s => (particlePairing μ (absoluteRate (densityScore μ w) e f U σN) s -
                particlePairing μ (materialLogRate v (densityScore μ w) e Q R σN) s) / N) T := by
  obtain ⟨μ,w,hu,hall⟩ := theorem1_endpoints hN ht hσN e hk hd hF h₀ hsol
  have hx := exact_of_endpoint ht hσN e hk hd hF hm hu h₀ ha
  have hb := hu.absolute_balance hN ht hσN e hk hd hF h₀
  refine ⟨μ,w,hu,hx,hb.of_zero hx.equality,?_⟩
  intro r S σ c hσ hc hr hp heq W U P R
  obtain ⟨hv,he⟩ := hall hσ hc hr hp heq
  obtain ⟨M,v,Q,hv',hz,hb'⟩ := hu.relative_balance hN ht hσN hc e hk hd hF h₀ hr hp heq
  exact ⟨hv,M,v,Q,hv',hz,fun z h => ⟨he z h,((hb' z h).of_zero hx.equality).normalize hN⟩⟩

end JabinWang
