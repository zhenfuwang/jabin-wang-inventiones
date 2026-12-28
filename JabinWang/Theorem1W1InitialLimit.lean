import JabinWang.Theorem1W1Initial
import JabinWang.EmpiricalChaos

/-!
# First-order propagation of chaos from initial laws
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

/-- Closed-interval propagation of chaos, including empirical risk,
for generally correlated initial densities. The laws and gradients
are chosen before any symmetry or asymptotic assumptions. -/
theorem corollary1_w1_from_initial_of_multiplier (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hν : ∀ N, 0 < N → 0 < ν N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → particleKL (torusVolume d) (p N) (r 0) ≠ ∞) :
    ∃ ρ w v, InitialLaws p ρ w e F f κ T ν ∧
      InitialFamily p ρ r v e F f κ T σ c ν (fun q => W1Reference q T c B (d*C)) ∧
      (Tendsto ν atTop (𝓝 σ) →
       Tendsto (fun N => particleKL (torusVolume d) (p N) (r 0)) atTop (𝓝 0) →
       Tendsto (fun N => intervalKL (ρ N) v T) atTop (𝓝 0) ∧
       Tendsto (fun N => intervalEmpiricalRisk (ρ N) v T) atTop (𝓝 0) ∧
       Tendsto (fun N => essentialEmpiricalRisk (ρ N) r T) atTop (𝓝 0) ∧
       ((∀ᶠ N in atTop, ExchangeableDensity (torusVolume d) (p N)) →
         ∀ k, 0 < k → Tendsto (fun N => intervalMarginalError k (ρ N) v T) atTop (𝓝 0))) := by
  obtain ⟨ρ, w, v, hw, h⟩ := theorem1_w1_from_initial_of_multiplier hT hσ hc e hk hd hF hb hr heq hν hn hm h₀
  refine ⟨ρ, w, v, hw, h, fun hlim hi => ?_⟩
  have he : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0) := by
    refine hi.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN using (h.initialKL hN).symm
  obtain ⟨h₁, h₂⟩ := h.toSelectedFamily.empirical_tendsto hlim he
  exact ⟨h.entropy_tendsto hlim hi, h₁, h₂, h.chaos hlim hi⟩

theorem corollary1_w1_from_initial (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hν : ∀ N, 0 < N → 0 < ν N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → particleKL (torusVolume d) (p N) (r 0) ≠ ∞) :
    ∃ ρ w v, InitialLaws p ρ w e F f κ T ν ∧
      InitialFamily p ρ r v e F f κ T σ c ν (fun q => W1Reference q T c B (d*C)) ∧
      (Tendsto ν atTop (𝓝 σ) →
       Tendsto (fun N => particleKL (torusVolume d) (p N) (r 0)) atTop (𝓝 0) →
       Tendsto (fun N => intervalKL (ρ N) v T) atTop (𝓝 0) ∧
       Tendsto (fun N => intervalEmpiricalRisk (ρ N) v T) atTop (𝓝 0) ∧
       Tendsto (fun N => essentialEmpiricalRisk (ρ N) r T) atTop (𝓝 0) ∧
       ((∀ᶠ N in atTop, ExchangeableDensity (torusVolume d) (p N)) →
         ∀ k, 0 < k → Tendsto (fun N => intervalMarginalError k (ρ N) v T) atTop (𝓝 0))) :=
  corollary1_w1_from_initial_of_multiplier hT hσ hc e hk hd hF
    (FieldMultiplier.of_top e hb) hr heq hν hn hm h₀

end JabinWang
