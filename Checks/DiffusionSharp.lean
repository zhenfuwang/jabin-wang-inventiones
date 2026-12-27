import Checks.DiffusionCriteria

/-!
# Sharpness of all three gradient thresholds with independent initial particles
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}

variable {m : ℕ → ℕ} {ν : ℕ → ℝ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}


theorem initial (hT : 0 ≤ T) (N : ℕ) (τ σ : ℝ) :
    heatParticles N τ T 0 = productDensity N (heatProfile σ 0) := by
  rw [heatParticles_at _ _ (left_mem_Icc.mpr hT)]
  congr 1
  funext x
  simp [heatProfile, heatAmplitude]

/-- Choose the particle gradients before the reference diffusivity
and the number of observed labels. The initial product is common to
every diffusivity, even at indices where the diffusivities are far apart. -/
theorem sharp_example (hT : 0 < T) (hν : ∀ N, 0 < N → 0 < ν N) :
    ∃ W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2),
      (∀ N, 0 < N → CompactEntropySolution (heatParticles N (ν N) T) (W N) shearBasis
        (shearField singularProfile) 0 lineKernel (ν N) T ∧
        ExchangeableOn (heatParticles N (ν N) T) T) ∧
      ∀ σ, 0 < σ →
       (∀ N, heatParticles N (ν N) T 0 = productDensity N (heatProfile σ 0) ∧
          particleKL (torusVolume 2) (heatParticles N (ν N) T 0) (heatProfile σ 0) = 0) ∧
       ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) →
         (Tendsto (fun N => marginalDerivativeError (m N) (W N) shearBasis (heatProfile σ) T)
            atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ)^1 * (σ - ν N)^2) atTop (𝓝 0)) ∧
         (Tendsto (fun N => euclideanSobolevError (m N) (heatParticles N (ν N) T) (W N)
            shearBasis (heatProfile σ) T) atTop (𝓝 0) ↔
            Tendsto (fun N => (m N:ℝ)^2 * (σ - ν N)^2) atTop (𝓝 0)) ∧
         (Tendsto (fun N => marginalSobolevError (m N) (heatParticles N (ν N) T) (W N)
            shearBasis (heatProfile σ) T) atTop (𝓝 0) ↔
            Tendsto (fun N => (m N:ℝ)^3 * (σ - ν N)^2) atTop (𝓝 0)) := by
  have hs (N) (hn : 0 < N) :
      ∃ w, CompactEntropySolution (heatParticles N (ν N) T) w shearBasis
        (shearField singularProfile) 0 lineKernel (ν N) T :=
    solution hT (hν N hn) N
  choose! W hw using hs
  exact ⟨W, fun N hn => ⟨hw N hn, symmetric _ _ _⟩, fun σ hσ =>
    ⟨fun N => ⟨initial hT.le N _ σ, heatParticles_initial N hT.le _ σ⟩,
      fun _ hm => gradient_iff hT hσ hν hw hm⟩⟩

end Checks.DiffusionGradient

end JabinWang
