import JabinWang.Lemma2Balance
import JabinWang.Theorem1W1Balance

/-!
# Lemma 2 from Definition 2 and the compact reference equation
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder

variable {p : ℝ × Cell d → ℝ}

/-- The input laws need only agree with their traces almost everywhere
in time. At the initial time the agreement is part of the data. -/
theorem Lemma2Bound.original (h : Lemma2Bound ρ q w e r v κ f I σ τ β T M)
    (hq : ParticleVersion ρ q T) (hv : ReferenceVersion r v T c)
    (hd : EntropyDefect (entropyDefect q w f κ τ) T) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      particleEntropy (torusVolume d) (ρ s) (r s) ≤
        particleEntropy (torusVolume d) (ρ 0) (r 0) + (∫ a in (0 : ℝ)..s, I a) -
          β * fisherIntegral ρ w e r s +
          lemma2Coefficient N (initialBoltzmann ρ) κ f β M s * s * |σ-τ| := by
  filter_upwards [hq.agree,hv.agree,ae_restrict_mem measurableSet_Icc] with s hs he ht
  rw [particleEntropy_congr_law _ hs, ← particleEntropy_congr_reference _ he]
  linarith only [h s ht,div_nonneg (hd.nonneg s ht) (Nat.cast_nonneg (α := ℝ) N)]

/-- Lemma 2. The signed contribution of the two singular interactions
uses the first-order integration by parts formula. No second derivative
of the reference or time derivative bound is required. The particle version is
independent of the lower viscosity bound and the log gradient bound. -/
theorem lemma2_transposed (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T) :
    ∃ q w p, EndpointSolution ρ q w e F f κ τ T ∧
      SelectedDensity r p T c B (d*C) ∧ ReferenceVersion r (Function.curry p) T c ∧
      EntropyDefect (entropyDefect q w f κ τ) T ∧
      LogScoreBound r T (Real.sqrt d * (FirstOrder.size r T / c)) ∧
      let I := interactionRate q w e (kernelMatrix hk hd) (kernelVector hk hd) p
      IntervalIntegrable I volume 0 T ∧
        ∀ v, ReferenceVersion r v T c → ∀ β M, 0 < β → β ≤ τ → LogScoreBound r T M →
          Lemma2Bound ρ q w e r v κ f I σ τ β T M := by
  obtain ⟨q,w,p,hq,_,hp,_,hv,hall⟩ :=
    theorem1_w1_balance hN hT hτ e hk hd hF h0 hsol hc hr heq
  have hu := RoughReference.terminal hN hT hτ e hk hd hF h0 hq
  exact ⟨q,w,p,hq,hp,hv,hu.defect,hr.score.log_bound hc,
    (hall _ hv).2.2.interaction,fun v hz β _ hβ hle hb =>
      hq.lemma2_bound hN hT hβ hle e hk hd hF h0 hr.measurable hz hb (hall v hz).2.2⟩
end JabinWang
