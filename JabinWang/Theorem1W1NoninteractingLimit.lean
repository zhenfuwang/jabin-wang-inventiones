import JabinWang.Theorem1W1Noninteracting
import JabinWang.NoninteractingScale

/-!
# Convergence of full or marginal gradients without interactions
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}
  {B C θ H S : ℝ} {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}
  {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ} {m : ℕ → ℕ} {j : ℕ}

open Inviscid

open Real

/-- These criteria apply even when all N labels are observed.
The weak gradients can be chosen independently of the drift. -/
theorem corollary1_w1_noninteracting_gradient_limit (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation 0 F r e σ T)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f 0 (ν N) T)
    (hw : ∀ᶠ N in atTop, GradientSlab (ρ N) (w N) e T)
    (hex : ∀ᶠ N in atTop, ExchangeableOn (ρ N) T) (m : ℕ → ℕ) :
    let H := fun N => particleKL (torusVolume d) (ρ N 0) (r 0)
    (NoninteractingScale m 1 H σ ν →
      Tendsto (fun N => marginalDerivativeError (m N) (w N) e r T) atTop (𝓝 0)) ∧
    (NoninteractingScale m 2 H σ ν →
      Tendsto (fun N => euclideanSobolevError (m N) (ρ N) (w N) e r T) atTop (𝓝 0)) ∧
    (NoninteractingScale m 3 H σ ν →
      Tendsto (fun N => marginalSobolevError (m N) (ρ N) (w N) e r T) atTop (𝓝 0)) := by
  intro H
  let G := FirstOrder.size r T
  let L := d * (G / c)
  let U := fun N => (H N).toReal + viscosityRate σ (ν N) L * T
  let D := gradientFactor T (4/(σ/2)) L
  have hb {j : ℕ} (hs : NoninteractingScale m j H σ ν) : ∀ᶠ N in atTop, 0 ≤ U N ∧
      marginalDerivativeError (m N) (w N) e r T ≤
        ENNReal.ofReal (D * √((m N : ℝ)^1 * U N)) ∧
      euclideanSobolevError (m N) (ρ N) (w N) e r T ≤
        ENNReal.ofReal (D * √((m N : ℝ)^2 * U N)) ∧
      marginalSobolevError (m N) (ρ N) (w N) e r T ≤
        ENNReal.ofReal (D * √((m N : ℝ)^3 * U N)) := by
    filter_upwards [eventually_gt_atTop 0, hs.positive, hs.finite, hex, hw,
      hs.viscosity.eventually (lt_mem_nhds (half_lt_self hσ))] with N hn hm hf he hwN hle
    exact theorem1_w1_noninteracting_sobolev hn hT hc e hF hr heq (hsol N hn) hwN
      (half_pos hσ) hle.le hf he hm
  refine ⟨fun hs => hs.gradient hσ L T D ?_, fun hs => hs.gradient hσ L T D ?_,
    fun hs => hs.gradient hσ L T D ?_⟩
  · exact (hb hs).mono fun _ h => h.2.1
  · exact (hb hs).mono fun _ h => h.2.2.1
  · exact (hb hs).mono fun _ h => h.2.2.2

end JabinWang
