import JabinWang.Lemma2Coefficient
import JabinWang.LogScoreBound
import JabinWang.Proposition1
import JabinWang.SelfTraces

/-!
# Lemma 2 on the closed time interval for first-order reference densities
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

/-- The constant in (31) uses the entropy of the given initial law,
even when a version has been chosen at exceptional times. -/
noncomputable def initialBoltzmann (ρ : ℝ → (Fin N → Cell d) → ℝ) :=
  logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0)

/-- Put the nonnegative difference in (8) on the left of Lemma 2.
The signed interaction is measured per particle. -/
def Lemma2Bound (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r v : ℝ → Cell d → ℝ) (κ : KernelDistribution d) (f : Cell d → ℝ)
    (I : ℝ → ℝ) (σ τ β T M : ℝ) : Prop :=
  ∀ s ∈ Icc 0 T,
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N +
      β * fisherIntegral ρ w e r s ≤
      particleEntropy (torusVolume d) (ρ 0) (r 0) + (∫ a in (0 : ℝ)..s, I a) +
        lemma2Coefficient N (initialBoltzmann ρ) κ f β M s * s * |σ-τ|

theorem EndpointSolution.lemma2_bound (hN : 0 < N) (hT : 0 < T) (hβ : 0 < β) (hle : β ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E) (h : EndpointSolution ρ q w e F f κ τ T)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hm : Measurable (Function.uncurry r)) (hv : ReferenceVersion r v T c)
    (hb : LogScoreBound r T M)
    (he : ScoreEvolution (jointVolume N d) q (densityScore q w) (canonicalScore N e r) I
      (fun s => particleEntropy (torusVolume d) (q s) (v s)) (entropyDefect q w f κ τ) σ τ T) :
    Lemma2Bound ρ q w e r v κ f I σ τ β T M := by
  have hu := RoughReference.terminal hN hT (hβ.trans_le hle) e hk hd hF h0 h
  intro s hs
  rw [h.version.fisher_integral hs.2, particleEntropy_congr_law _ h.version.initial,
    ← particleEntropy_congr_reference (q 0) hv.initial]
  rcases hs.1.eq_or_lt with hz | ht
  · subst s
    simp [hu.defect.initial,fisherIntegral,relativeInformation,particleLaw,scoreEnergy]
  have hp := h.solution.score_bound hN hβ hle e.orthonormal hk hd hF
    (h.version.initial_absolute.symm.trans_ne h0) hs
  dsimp only at hp
  rw [← initial_logPairing_congr h.version.initial] at hp
  rw [lemma2Coefficient_mul ht]
  exact he.linear_remainder hle hs hp (hb.energy hm e.orthonormal hu.probability hs hN)
end JabinWang
