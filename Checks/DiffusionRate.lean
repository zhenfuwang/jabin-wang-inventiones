import Checks.DiffusionSharp
import Checks.DiffusionFixed
import Checks.HeatRate

/-!
# Critical marginal orders at the diffusivity scale of Theorem 1
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}

variable {m : ℕ → ℕ} {u v t ν : ℕ → ℝ}

theorem rate_iff (hν : ∀ N, 0 < N → ν N = belowDiffusion N ∨ ν N = aboveDiffusion N)
    (m : ℕ → ℕ) (j : ℕ) :
    Tendsto (fun N => (m N:ℝ)^j * (1 - ν N)^2) atTop (𝓝 0) ↔
    Tendsto (fun N => (m N:ℝ)^j / N) atTop (𝓝 0) := by
  have he : ∀ᶠ N in atTop, (1 - ν N)^2 = 1/4/N := by
    filter_upwards [eventually_gt_atTop 0] with N hn
    rcases hν N hn with h|h
    · rw [h, belowDiffusion_square]
    · rw [h, aboveDiffusion_square]
  constructor
  · intro h
    have ht := h.mul_const 4
    rw [zero_mul] at ht
    exact ht.congr' (he.mono fun N he' => by rw [he']; ring)
  · intro h
    have ht := h.div_const 4
    rw [zero_div] at ht
    exact ht.congr' (he.mono fun N he' => by dsimp only; rw [he']; ring)

/-- Diffusion alone gives all three critical orders. Signs may vary
with N. The choice from above obeys the ordering in Theorem 1. -/
theorem critical_orders (hT : 0 < T)
    (hν : ∀ N, 0 < N → ν N = belowDiffusion N ∨ ν N = aboveDiffusion N) :
    ∃ W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2),
      (∀ N, 0 < N → CompactEntropySolution (heatParticles N (ν N) T) (W N) shearBasis
        (shearField singularProfile) 0 lineKernel (ν N) T ∧
        ExchangeableOn (heatParticles N (ν N) T) T) ∧
      (∀ N, heatParticles N (ν N) T 0 = productDensity N (heatProfile 1 0) ∧
        particleKL (torusVolume 2) (heatParticles N (ν N) T 0) (heatProfile 1 0) = 0) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) →
        (Tendsto (fun N => intervalMarginalError (m N) (heatParticles N (ν N) T)
           (heatProfile 1) T) atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ) / N) atTop (𝓝 0)) ∧
        (Tendsto (fun N => marginalDerivativeError (m N) (W N) shearBasis (heatProfile 1) T)
           atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ) / N) atTop (𝓝 0)) ∧
        (Tendsto (fun N => euclideanSobolevError (m N) (heatParticles N (ν N) T) (W N)
           shearBasis (heatProfile 1) T) atTop (𝓝 0) ↔
           Tendsto (fun N => (m N:ℝ)^2 / N) atTop (𝓝 0)) ∧
        (Tendsto (fun N => marginalSobolevError (m N) (heatParticles N (ν N) T) (W N)
           shearBasis (heatProfile 1) T) atTop (𝓝 0) ↔
           Tendsto (fun N => (m N:ℝ)^3 / N) atTop (𝓝 0)) := by
  have hv (N) (hn : 0 < N) : 0 < ν N := by
    rcases hν N hn with h|h
    · rw [h]
      exact lt_of_lt_of_le (by norm_num) (belowDiffusion_range hn).1
    · rw [h]
      exact zero_lt_one.trans (aboveDiffusion_gt hn)
  obtain ⟨W,hw,hu⟩ := sharp_example hT hv
  obtain ⟨hi,he⟩ := hu 1 zero_lt_one
  refine ⟨W,hw,hi,fun m hm => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := he m hm
  have hd := (density_iff (right_mem_Ioc.mpr hT) zero_le_one
    ((eventually_gt_atTop 0).mono fun N hn => (hv N hn).le) hm).2.2
  have hs := rate_iff hν m 1
  simp only [pow_one] at hs h₁
  exact ⟨hd.trans hs, h₁.trans hs, h₂.trans (rate_iff hν m 2), h₃.trans (rate_iff hν m 3)⟩

end Checks.DiffusionGradient

end JabinWang
