import JabinWang.ReferenceClassical
import JabinWang.Theorem1SobolevTimes

/-!
# Theorem 1 with the attained magnitude of the classical gradient
-/

namespace JabinWang

open MeasureTheory Filter Set SobolevTrace
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {j : Fin d}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {σ : ℝ}
  {N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {f : Cell d → ℝ} {τ : ℝ}

open FirstOrder

theorem w1ComparisonConstant_at {G : ℝ} (hG : 0 ≤ G)
    (he : gradientMaximum r T = ENNReal.ofReal G) (β : ℝ) :
    w1ComparisonConstant ρ r f T σ τ β c =
      w1Rate d σ τ β (initialBoltzmann ρ / N) (divergenceSize f) (G / c) := by
  unfold w1ComparisonConstant w1MatchedConstant w1SplitConstant
  rw [he, ENNReal.toReal_ofReal hG]
  rfl

/-- The maximum uses ordinary spatial derivatives of a single selected
version. The same point works for every diffusion floor and every time. -/
theorem theorem1_classical (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    ∃ v q, ClassicalReference r v T c ∧ SpaceTimeFluxEquation κ F v e σ T ∧
      ParticleVersion ρ q T ∧ EntropySolution q e F f κ τ T ∧ (∀ s x, 0 ≤ q s x) ∧
      (∀ s ∈ Icc 0 T, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1) ∧
      ∃ t ∈ Icc 0 T, ∃ x ∈ Icc (0 : Cell d) 1,
        let G := classicalLength (v t) x
        gradientMaximum r T = ENNReal.ofReal G ∧
        (∀ u ∈ Icc 0 T, ∀ y, classicalLength (v u) y ≤ G) ∧
        ∀ β, 0 < β → β ≤ τ → ∀ s ∈ Icc 0 T,
          particleKL (torusVolume d) (q s) (v s) + 1/N ≤ shiftedKLUpper ρ r κ σ τ
            (w1Rate d σ τ β (initialBoltzmann ρ / N) (divergenceSize f) (G / c)) s := by
  obtain ⟨v,q,hv,he,hq,hq',hn,hm,hu⟩ :=
    theorem1_sobolev_closed hN hT hτ e hk hd hF hc hr heq hsol
  obtain ⟨t,ht,x,hx,hg,hl⟩ := hv.classical.gradient_attained hT
  refine ⟨v,q,hv.classical,he,hq,hq',hn,hm,t,ht,x,hx,hg,hl,fun β hβ hb s hs => ?_⟩
  have hu' := hu β hβ hb s hs
  rw [w1ComparisonConstant_at (Real.sqrt_nonneg _) hg] at hu'
  exact hu'

end JabinWang
