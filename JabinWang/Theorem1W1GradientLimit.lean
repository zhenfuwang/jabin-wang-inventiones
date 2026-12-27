import JabinWang.Theorem1W1GradientBound
import JabinWang.MarginalScale

/-!
# Weighted Sobolev convergence for a first-order reference
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}
  {B C θ H S : ℝ} {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

open Inviscid

open Real

/-- The marginal order may grow at a rate determined by the actual
initial errors. Symmetry is needed only for sufficiently large N. -/
theorem corollary1_w1_gradient_limit (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e F f κ (ν N) T)
    (hex : ∀ᶠ N in atTop, ExchangeableOn (ρ N) T) (m : ℕ → ℕ) :
    let H := fun N => particleKL (torusVolume d) (ρ N 0) (r 0)
    (MarginalScale m 1 H σ ν →
      Tendsto (fun N => marginalDerivativeError (m N) (w N) e r T) atTop (𝓝 0)) ∧
    (MarginalScale m 2 H σ ν →
      Tendsto (fun N => euclideanSobolevError (m N) (ρ N) (w N) e r T) atTop (𝓝 0)) ∧
    (MarginalScale m 3 H σ ν →
      Tendsto (fun N => marginalSobolevError (m N) (ρ N) (w N) e r T) atTop (𝓝 0)) := by
  intro H
  let G := FirstOrder.size r T
  let L := d * (G / c)
  let A := FirstOrder.quadraticGrowth κ (σ/2/2) c G
  let U := fun N => shiftedUpper N (H N).toReal A (viscosityRate σ (ν N) L) T
  let D := gradientFactor T (4/(σ/2)) L
  have hb {j : ℕ} (hs : MarginalScale m j H σ ν) : ∀ᶠ N in atTop, 0 ≤ U N ∧
      marginalDerivativeError (m N) (w N) e r T ≤
        ENNReal.ofReal (D * √((m N : ℝ)^1 * U N)) ∧
      euclideanSobolevError (m N) (ρ N) (w N) e r T ≤
        ENNReal.ofReal (D * √((m N : ℝ)^2 * U N)) ∧
      marginalSobolevError (m N) (ρ N) (w N) e r T ≤
        ENNReal.ofReal (D * √((m N : ℝ)^3 * U N)) := by
    filter_upwards [eventually_gt_atTop 0, hs.positive, hs.finite, hex,
      hs.viscosity.eventually (lt_mem_nhds (half_lt_self hσ))] with N hn hm hf he hle
    exact theorem1_w1_gradient_bound hn hT hc e hk hd hF hr heq (hsol N hn)
      (half_pos hσ) hle.le hf he hm
  refine ⟨fun hs => hs.gradient hσ A L T D ?_, fun hs => hs.gradient hσ A L T D ?_,
    fun hs => hs.gradient hσ A L T D ?_⟩
  · exact (hb hs).mono fun _ h => ⟨h.1, h.2.1⟩
  · exact (hb hs).mono fun _ h => ⟨h.1, h.2.2.1⟩
  · exact (hb hs).mono fun _ h => ⟨h.1, h.2.2.2⟩

end JabinWang
