import Checks.DiffusionMarginal
import JabinWang.GradientLowerScale

/-!
# Sharp conditions for heat marginals on moving time intervals
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}

variable {m : ℕ → ℕ} {u v t ν : ℕ → ℝ}

/-- Both diffusivities and the horizon may vary with N. Either
diffusivity may vanish or tend to infinity. Only positivity of the
horizon is needed for the essential supremum. -/
theorem moving_iff (ht : ∀ᶠ N in atTop, 0 < t N)
    (hu : ∀ᶠ N in atTop, 0 ≤ u N) (hv : ∀ᶠ N in atTop, 0 ≤ v N)
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    let E := fun N => essentialMarginalError (m N) (heatParticles N (v N) (t N))
      (heatProfile (u N)) (t N)
    let I := fun N => intervalMarginalError (m N) (heatParticles N (v N) (t N))
      (heatProfile (u N)) (t N)
    let R := fun N => (m N : ℝ) * scale (u N) (v N) (t N)^2
    (Tendsto E atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) ∧
    (Tendsto I atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0)) := by
  intro E I R
  have hb : ∀ᶠ N in atTop,
      ENNReal.ofReal (exp (-1)/32 * min (√(R N)) 1) ≤ E N ∧
      E N ≤ I N ∧ I N ≤ ENNReal.ofReal (3 * √(R N)) := by
    filter_upwards [ht,hu,hv,hm] with N ht' hu' hv' hm'
    obtain ⟨hl,he,hr⟩ := interval_bounds ht' hu' hv' hm'.1 hm'.2
    unfold R
    rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq (scale_nonneg ht'.le hu' hv')]
    exact ⟨hl, he, hr.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (min_le_left _ _) (by norm_num)))⟩
  have hx (N) : 0 ≤ R N := by unfold R; positivity
  exact ⟨tendsto_iff_truncated_sqrt (by positivity) hx (hb.mono fun _ h => h.1)
      (hb.mono fun _ h => h.2.1.trans h.2.2),
    tendsto_iff_truncated_sqrt (by positivity) hx (hb.mono fun _ h => h.1.trans h.2.1)
      (hb.mono fun _ h => h.2.2)⟩

/-- A single time slice can also be tracked, even at moving times. -/
theorem slice_iff {s : ℕ → ℝ} (hs : ∀ᶠ N in atTop, s N ∈ Icc 0 (t N))
    (hu : ∀ᶠ N in atTop, 0 ≤ u N) (hv : ∀ᶠ N in atTop, 0 ≤ v N)
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    Tendsto (fun N => marginalError (torusVolume 2) (m N)
      (heatParticles N (v N) (t N) (s N)) (heatProfile (u N) (s N))) atTop (𝓝 0) ↔
    Tendsto (fun N => (m N : ℝ) *
      (heatAmplitude (v N) (s N) - heatAmplitude (u N) (s N))^2) atTop (𝓝 0) := by
  apply tendsto_iff_truncated_sqrt (C := 1/16) (D := 2)
    (by norm_num) (fun _ => by positivity)
  · filter_upwards [hs,hu,hv,hm] with N hs' hu' hv' hm'
    rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq_eq_abs, one_div, inv_mul_eq_div]
    exact (marginal hu' hv' hs' hm'.1 hm'.2).1
  · filter_upwards [hs,hu,hv,hm] with N hs' hu' hv' hm'
    rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq_eq_abs]
    exact (marginal hu' hv' hs' hm'.1 hm'.2).2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))

end Checks.DiffusionGradient

end JabinWang
