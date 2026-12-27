import Checks.TwoModesScale
import JabinWang.Theorem1W1GradientLimit

/-!
# Exact thresholds with a prescribed initial amplitude
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

variable {m : ℕ → ℕ} {A : ℕ → ℝ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

def Admissible (A : ℕ → ℝ) : Prop := ∀ N, 0 < N → size N ≤ A N ∧ A N ≤ 1

theorem Admissible.pos (h : Admissible A) (hn : 0 < N) : 0 < A N :=
  (size_pos hn).trans_le (h N hn).1

theorem Admissible.scale (h : Admissible A) (hT : 0 ≤ T) (hm : ∀ᶠ N in atTop, 0 < m N)
    {j : ℕ} (ht : Tendsto (fun N => (m N:ℝ)^j * A N ^ 2) atTop (𝓝 0)) :
    MarginalScale m j (fun N => particleKL (torusVolume 2) (particles (A N) T N 0) (reference 0))
      1 (fun _ => 1) := by
  refine ⟨hm, ?_, ?_, by simp⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun N => by positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    have hh := pow_le_pow_left₀ (size_pos hn).le (h N hn).1 2
    rw [size_sq] at hh
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hh (pow_nonneg
      (Nat.cast_nonneg (m N) : (0:ℝ) ≤ m N) j)
  · have hu := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    exact mul_le_mul_left' (initial hT hn (h.pos hn).le (h N hn).2) _

/-- The same family realizes the thresholds for all three norms. -/
theorem gradient_iff (hT : 0 < T) (h : Admissible A)
    (hw : ∀ N, 0 < N → CompactEntropySolution (particles (A N) T N) (W N) shearBasis
      (shearField singularProfile) 0 lineKernel 1 T)
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    (Tendsto (fun N => marginalDerivativeError (m N) (W N) shearBasis reference T) atTop (𝓝 0) ↔
      Tendsto (fun N => (m N:ℝ)^1 * A N ^ 2) atTop (𝓝 0)) ∧
    (Tendsto (fun N => euclideanSobolevError (m N) (particles (A N) T N) (W N) shearBasis
      reference T) atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ)^2 * A N ^ 2) atTop (𝓝 0)) ∧
    (Tendsto (fun N => marginalSobolevError (m N) (particles (A N) T N) (W N) shearBasis
      reference T) atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ)^3 * A N ^ 2) atTop (𝓝 0)) := by
  obtain ⟨B,hr⟩ := regularity hT.le
  obtain ⟨h1,h2,h3⟩ := corollary1_w1_gradient_limit hT zero_lt_one
    (by norm_num : (0:ℝ) < 1/2) (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem (singularShear_current 1).1 hr (flux hT)
    hw (Eventually.of_forall fun N => symmetric (A N) T N) m
  have hp := hm.mono fun _ hn => hn.1
  have hc := mul_pos hT (factor_pos T)
  have hl (N : ℕ) (hm' : 0 < m N ∧ m N ≤ N) :=
    let hn := hm'.1.trans_le hm'.2
    truncated_bounds hT (h.pos hn) (h N hn).2 (hw N hn) hm'.1 hm'.2
  exact ⟨⟨tendsto_of_truncated hc (fun _ => by positivity) (hm.mono fun N hN => (hl N hN).1),
        fun he => h1 (h.scale hT.le hp he)⟩,
    ⟨tendsto_of_truncated hc (fun _ => by positivity) (hm.mono fun N hN => (hl N hN).2.1),
        fun he => h2 (h.scale hT.le hp he)⟩,
    ⟨tendsto_of_truncated hc (fun _ => by positivity) (hm.mono fun N hN => (hl N hN).2.2),
        fun he => h3 (h.scale hT.le hp he)⟩⟩

end JabinWang.Checks.TwoModes
