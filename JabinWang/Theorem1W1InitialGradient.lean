import JabinWang.Theorem1W1Initial
import JabinWang.Theorem1W1Weighted
import JabinWang.Theorem1W1GradientLimit

/-!
# Fisher and gradient convergence from prescribed initial densities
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

theorem InitialLaws.scale (h : InitialLaws p ρ w e F f κ T ν)
    (hs : MarginalScale m j (fun N => particleKL (torusVolume d) (p N) (r 0)) σ ν) :
    MarginalScale m j (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) σ ν := by
  refine hs.congr ?_
  filter_upwards [eventually_gt_atTop 0] with N hn using (h.initialKL (r := r) hn).symm

/-- The initial weight uses the supplied densities. No exchangeability
is required for this estimate. -/
theorem InitialLaws.weighted_information (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (h : InitialLaws p ρ w e F f κ T ν)
    (hs : MarginalScale m j (fun N => particleKL (torusVolume d) (p N) (r 0)) σ ν) :
    TendstoUniformlyOn (fun N s => (m N : ℝ)^j * fisherIntegral (ρ N) (w N) e r s)
      (fun _ => 0) atTop (Icc 0 T) :=
  corollary1_w1_weighted_information h.time hσ hc e hk hd hF hr heq h.entropy (h.scale hs)

/-- The same gradients work for each admissible sequence of orders.
Symmetry is imposed only at the initial time and only eventually. -/
theorem InitialLaws.gradient_limit (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (h : InitialLaws p ρ w e F f κ T ν)
    (he : ∀ᶠ N in atTop, ExchangeableDensity (torusVolume d) (p N)) (m : ℕ → ℕ) :
    let H := fun N => particleKL (torusVolume d) (p N) (r 0)
    (MarginalScale m 1 H σ ν →
      Tendsto (fun N => marginalDerivativeError (m N) (w N) e r T) atTop (𝓝 0)) ∧
    (MarginalScale m 2 H σ ν →
      Tendsto (fun N => euclideanSobolevError (m N) (ρ N) (w N) e r T) atTop (𝓝 0)) ∧
    (MarginalScale m 3 H σ ν →
      Tendsto (fun N => marginalSobolevError (m N) (ρ N) (w N) e r T) atTop (𝓝 0)) := by
  obtain ⟨h₁,h₂,h₃⟩ := corollary1_w1_gradient_limit h.time hσ hc e hk hd hF hr heq
    h.entropy (h.symmetric he) m
  exact ⟨fun hs => h₁ (h.scale hs), fun hs => h₂ (h.scale hs), fun hs => h₃ (h.scale hs)⟩

end JabinWang
