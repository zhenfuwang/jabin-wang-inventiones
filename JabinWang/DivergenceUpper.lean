import JabinWang.JointEntropyLimit
import JabinWang.DivergenceIntegrated

/-!
# A shifted exponential bound for the full particle law
-/

namespace JabinWang
namespace DivergenceEstimate

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {N d : ℕ} {κ : KernelDistribution d}
  {U : Fin d → Cell d → ℝ} {B : ℝ}


/-- Keep the half-unit shift on both sides of the estimate. -/
def upper (H A C t : ℝ) : ℝ := Real.exp (A * t) * (H + 1 / 2 + C * t) - 1 / 2

theorem upper_time {H A C t T : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ht : t ∈ Icc 0 T) : upper H A C t ≤ upper H A C T := by
  have ht₀ := ht.1
  have hT := ht.1.trans ht.2
  unfold upper
  gcongr <;> exact ht.2

theorem upper_zero {H A C : ℕ → ℝ} (T : ℝ)
    (hh : Tendsto H atTop (𝓝 0)) (ha : Tendsto A atTop (𝓝 0)) (hc : Tendsto C atTop (𝓝 0)) :
    Tendsto (fun N => ENNReal.ofReal (upper (H N) (A N) (C N) T)) atTop (𝓝 0) := by
  have h := (((ha.mul_const T).rexp.mul ((hh.add_const (1 / 2)).add (hc.mul_const T))).sub_const
    (1 / 2))
  simpa only [zero_mul, Real.exp_zero, zero_add, add_zero, one_mul, sub_self, ENNReal.ofReal_zero]
    using ENNReal.tendsto_ofReal h

theorem growth_formula (κ : KernelDistribution d) (σ : ℝ) :
    growth κ σ = 8 * d * negativeNorm (kernelDiv κ)^2 / σ := by
  unfold growth
  ring

theorem growth_divergence_free (hd : DivergenceFreeKernel κ) (σ : ℝ) :
    growth κ σ = 0 := by
  have hz := le_antisymm hd.div_size.norm_le (negativeNorm_nonneg _)
  simp [growth, hz]

theorem growth_large_viscosity (κ : KernelDistribution d) {τ : ℕ → ℝ}
    (ht : Tendsto τ atTop atTop) :
    Tendsto (fun N => growth κ (τ N)) atTop (𝓝 0) := by
  simp_rw [growth_formula]
  exact tendsto_const_nhds.div_atTop ht

end

end DivergenceEstimate

end JabinWang
