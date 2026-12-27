import Checks.TwoModesFamily

/-!
# A single family realizing the three sharp gradient thresholds in Theorem 1
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

variable {m : ℕ → ℕ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem size_admissible : Admissible size := fun _ hn => ⟨le_rfl, size_le hn⟩

theorem order_iff (hT : 0 < T)
    (hw : ∀ N, 0 < N → CompactEntropySolution (particles (size N) T N) (W N) shearBasis
      (shearField singularProfile) 0 lineKernel 1 T)
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    (Tendsto (fun N => marginalDerivativeError (m N) (W N) shearBasis reference T) atTop (𝓝 0) ↔
      Tendsto (fun N => (m N:ℝ) / N) atTop (𝓝 0)) ∧
    (Tendsto (fun N => euclideanSobolevError (m N) (particles (size N) T N) (W N) shearBasis
      reference T) atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ)^2 / N) atTop (𝓝 0)) ∧
    (Tendsto (fun N => marginalSobolevError (m N) (particles (size N) T N) (W N) shearBasis
      reference T) atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ)^3 / N) atTop (𝓝 0)) := by
  simpa only [pow_one, size_sq, mul_one_div] using gradient_iff hT size_admissible hw hm

/-- The gradient fields are chosen before the marginal orders. All
limits concern the same smooth reference and the same particle laws. -/
theorem sharp_example (hT : 0 < T) :
    ∃ W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2),
      (∀ N, 0 < N → CompactEntropySolution (particles (size N) T N) (W N) shearBasis
        (shearField singularProfile) 0 lineKernel 1 T ∧
        ExchangeableOn (particles (size N) T N) T ∧
        particleKL (torusVolume 2) (particles (size N) T N 0) (reference 0) ≤
          ENNReal.ofReal (1 / N)) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) →
        (Tendsto (fun N => marginalDerivativeError (m N) (W N) shearBasis reference T) atTop (𝓝 0) ↔
          Tendsto (fun N => (m N:ℝ) / N) atTop (𝓝 0)) ∧
        (Tendsto (fun N => euclideanSobolevError (m N) (particles (size N) T N) (W N) shearBasis
          reference T) atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ)^2 / N) atTop (𝓝 0)) ∧
        (Tendsto (fun N => marginalSobolevError (m N) (particles (size N) T N) (W N) shearBasis
          reference T) atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ)^3 / N) atTop (𝓝 0)) := by
  have hw (N : ℕ) : ∃ w, 0 < N → CompactEntropySolution (particles (size N) T N) w shearBasis
      (shearField singularProfile) 0 lineKernel 1 T := by
    by_cases hn : 0 < N
    · obtain ⟨v,hv⟩ := solution hT (size_pos hn).le (size_le hn) N
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun hn' => (hn hn').elim⟩
  choose W hW using hw
  exact ⟨W, fun N hn => ⟨hW N hn, symmetric _ _ _, initial_rate hT.le hn⟩,
    fun _ hm => order_iff hT hW hm⟩

end JabinWang.Checks.TwoModes
