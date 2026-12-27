import JabinWang.InitialRelative

/-!
# The rate in (13) directly from the reference equation and product initial data
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}

/-- The initial reference is only prescribed up to null sets. Its
product is automatically an exchangeable density of finite entropy. -/
theorem theorem1_from_product (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N) :
    ∃ v ρ, InitialFamily (fun N => productDensity N (r 0)) ρ r v e F f κ T σ c τ := by
  obtain ⟨_,hv⟩ := theorem1_quadratic_uniform hT hc e hk hd hF hr (referenceExponent_mem d) heq
  have hi := hv.initial_product hT.le
  exact theorem1_family_from_relative hT hσ hc e hk hd hF hb hr heq hτ
    (fun N _ => (hi N).1) (fun N _ => (hi N).2.1)
    (fun N _ => (hi N).2.2.trans_ne ENNReal.zero_ne_top)

/-- Explicit uniform estimates for all positive particle counts and all
orders of marginals, including sublinear orders that tend to infinity. -/
theorem corollary1_from_product {S : ℝ} (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hθ : 0 < θ) (hτ : ∀ N, 0 < N → θ ≤ τ N) (hS : 0 ≤ S)
    (hdiff : ∀ N, 0 < N → (σ - τ N) ^ 2 ≤ S / N) :
    let G := FirstOrder.size r T
    let A := FirstOrder.quadraticGrowth κ θ c G
    let C := quadraticRateConstant 0 S A (d * (G / c)) θ T
    (∃ v ρ, InitialFamily (fun N => productDensity N (r 0)) ρ r v e F f κ T σ c τ ∧
      (∀ N, 0 < N → intervalKL (ρ N) v T ≤ ENNReal.ofReal (C / N) ∧
        ∀ k, 0 < k → intervalMarginalError k (ρ N) v T ≤
          ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N)) ∧
      (∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
          Tendsto (fun N => intervalMarginalError (m N) (ρ N) v T) atTop (𝓝 0))) := by
  intro G A C
  obtain ⟨v,ρ,h⟩ := theorem1_from_product hT hσ hc e hk hd hF hb hr heq
    (fun N hi => hθ.trans_le (hτ N hi))
  have hu (N : ℕ) (hn : 0 < N) : intervalKL (ρ N) v T ≤ ENNReal.ofReal (C / N) ∧
      ∀ k, 0 < k → intervalMarginalError k (ρ N) v T ≤
        ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N) := by
    have hi := (h.initial_product hT.le N).2.2
    have hl := h.rate hn hθ (hτ N hn) (le_refl 0) hS (hi.trans_le (zero_le _)) (hdiff N hn)
    exact ⟨hl.1, hl.2 (productDensity_exchangeable _ _ _)⟩
  refine ⟨v,ρ,h,hu,fun m hp hm => tendsto_of_marginal_rate (C := C) ?_ hm⟩
  filter_upwards [eventually_gt_atTop 0, hp] with N hn hm' using (hu N hn).2 _ hm'

/-- For equal diffusivities the entropy constant is exp(A T) - 1. -/
theorem corollary1_product_equal (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T) :
    let C := Real.exp (FirstOrder.quadraticGrowth κ σ c (FirstOrder.size r T) * T) - 1
    (∃ v ρ, InitialFamily (fun N => productDensity N (r 0)) ρ r v e F f κ T σ c (fun _ => σ) ∧
      (∀ N, 0 < N → intervalKL (ρ N) v T ≤ ENNReal.ofReal (C / N) ∧
        ∀ k, 0 < k → intervalMarginalError k (ρ N) v T ≤
          ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N)) ∧
      (∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
          Tendsto (fun N => intervalMarginalError (m N) (ρ N) v T) atTop (𝓝 0))) := by
  simpa only [quadraticRateConstant, zero_div, zero_mul, zero_add, add_zero, mul_one] using
    (corollary1_from_product (τ := fun _ => σ) hT hσ hc e hk hd hF hb hr heq hσ
      (fun _ _ => le_rfl) (le_refl 0) (by simp))

end JabinWang
