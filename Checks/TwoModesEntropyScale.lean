import Checks.TwoModesFree

/-!
# The amplitude and the actual relative entropy give the same observation scales
-/

namespace JabinWang
namespace Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}


variable {m : ℕ → ℕ} {j : ℕ} {A : ℕ → ℝ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

/-- The weighted scale may be read off from the prescribed law without
knowing the perturbation parameter. No lower bound on its size is needed. -/
theorem entropy_scale_iff (hT : 0 ≤ T) (h : ∀ N, 0 < N → A N ∈ Icc 0 1)
    (m : ℕ → ℕ) (j : ℕ) :
    (Tendsto (fun N => (m N : ℝ≥0∞)^j *
      particleKL (torusVolume 2) (particles (A N) T N 0) (reference 0)) atTop (𝓝 0)) ↔
    Tendsto (fun N => (m N:ℝ)^j * A N^2) atTop (𝓝 0) := by
  constructor
  · intro ht
    have hu : Tendsto (fun N => ENNReal.ofReal ((m N:ℝ)^j * (A N^2 / 8192))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ => zero_le _) ?_
      filter_upwards [eventually_gt_atTop 0] with N hn
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
      exact mul_le_mul_of_nonneg_left (initial_lower hT hn (h N hn).1 (h N hn).2) (zero_le _)
    have hv : Tendsto (fun N => (m N:ℝ)^j * (A N^2 / 8192)) atTop (𝓝 0) := by
      have hn (N : ℕ) : 0 ≤ (m N:ℝ)^j * (A N^2 / 8192) := by positivity
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (hn _), ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu
    have he := hv.mul_const 8192
    rw [zero_mul] at he
    exact he.congr' (Eventually.of_forall fun _ => by ring)
  · intro ht
    have hu := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    exact mul_le_mul_of_nonneg_left (initial hT hn (h N hn).1 (h N hn).2) (zero_le _)

theorem truncated_nonneg (hT : 0 < T) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hw : CompactEntropySolution (particles a T N) w shearBasis
      (shearField singularProfile) 0 lineKernel 1 T) (hk : 0 < k) (hle : k ≤ N) :
    let cost := fun j : ℕ => ENNReal.ofReal (T * factor T * min (√((k:ℝ)^j * a^2)) 1)
    cost 1 ≤ marginalDerivativeError k w shearBasis reference T ∧
    cost 2 ≤ euclideanSobolevError k (particles a T N) w shearBasis reference T ∧
    cost 3 ≤ marginalSobolevError k (particles a T N) w shearBasis reference T := by
  rcases ha.eq_or_lt with he|he
  · subst a
    simp
  exact truncated_bounds hT he hb hw hk hle

end Checks.TwoModes

end JabinWang
