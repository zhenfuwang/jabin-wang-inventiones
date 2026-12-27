import JabinWang.Theorem1W1GradientBound
import JabinWang.GradientErrors
import JabinWang.Noninteracting

/-!
# Gradient errors without a finite particle correction
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p : ℝ × Cell d → ℝ} {B' C : ℝ}

open FirstOrder
open RoughReference

variable {T : ℝ}

open Real

/-- With no interaction there is no error of order 1/N, even for
the gradient of the full joint density. The gradient can come from
a different equation satisfied by the same density. -/
theorem theorem1_w1_noninteracting_sobolev (hN : 0 < N) (hT : 0 < T) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation 0 F r e σ T)
    (hsol : EntropySolution ρ e F f 0 τ T) (hw : GradientSlab ρ w e T)
    (hθ : 0 < θ) (hle : θ ≤ τ) (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞)
    (hex : ExchangeableOn ρ T) {k : ℕ} (hk : 0 < k) :
    let L := d * (FirstOrder.size r T / c)
    let A := gradientFactor T (4/θ) L
    let H := (particleKL (torusVolume d) (ρ 0) (r 0)).toReal + viscosityRate σ τ L * T
    0 ≤ H ∧
    marginalDerivativeError k w e r T ≤ ENNReal.ofReal (A * √((k : ℝ)^1 * H)) ∧
    euclideanSobolevError k ρ w e r T ≤ ENNReal.ofReal (A * √((k : ℝ)^2 * H)) ∧
    marginalSobolevError k ρ w e r T ≤ ENNReal.ofReal (A * √((k : ℝ)^3 * H)) := by
  obtain ⟨u,hu⟩ := hsol
  have h := theorem1_w1_marginal_fisher hN hT (hθ.trans_le hle) hc e
    NegSobolev.zero DivergenceFreeKernel.zero.div_mem hF hr heq hu h0
  obtain ⟨h₁,h₂,h₃⟩ := hw.gradient_errors_eq e h.joint k r
  have ha := theorem1_w1_gradient_bound hN hT hc e NegSobolev.zero
    DivergenceFreeKernel.zero.div_mem hF hr heq hu hθ hle h0 hex hk
  have he (x y z s : ℝ) :
      shiftedUpper N x (FirstOrder.quadraticGrowth (0 : KernelDistribution d) (θ/2) c y) z s =
        x + z * s := by
    simp [FirstOrder.quadraticGrowth, kernelNorm_zero, shiftedUpper]
    ring
  dsimp only at ha ⊢
  rw [h₁,h₂,h₃]
  simpa only [he] using ha

end JabinWang
