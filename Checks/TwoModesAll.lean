import Checks.TwoModesEntropyScale

/-!
# Necessary and sufficient conditions at all amplitudes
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


variable {m : ℕ → ℕ} {A : ℕ → ℝ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

/-- The equivalences persist at arbitrarily small amplitudes, even
with k = N and even if the perturbation sometimes vanishes. -/
theorem gradient_iff_all (hT : 0 < T) (h : ∀ N, 0 < N → A N ∈ Icc 0 1)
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
  have hp := hm.mono fun _ hn => hn.1
  have hc := mul_pos hT (factor_pos T)
  let H := fun N => particleKL (torusVolume 2) (particles (A N) T N 0) (reference 0)
  have hs {j : ℕ} (ht : Tendsto (fun N => (m N:ℝ)^j * A N ^ 2) atTop (𝓝 0)) :
      NoninteractingScale m j H 1 (fun _ => 1) :=
    ⟨hp, (entropy_scale_iff hT.le h m j).mpr ht, by simp⟩
  have hg : ∀ᶠ N in atTop, GradientSlab (particles (A N) T N) (W N) shearBasis T := by
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact line_slab hT hn (h N hn).1 (h N hn).2 (hw N hn)
  obtain ⟨h1,h2,h3⟩ := corollary1_w1_noninteracting_gradient_limit hT zero_lt_one
    (by norm_num : (0:ℝ) < 1/2) (EuclideanSpace.basisFun (Fin 2) ℝ)
    (singularShear_current 1).1 hr (flux_zero hT) (ν := fun _ => 1)
    (fun N hn => solution_zero hT (h N hn).1 (h N hn).2 N) hg
    (Eventually.of_forall fun N => symmetric (A N) T N) m
  have hl (N : ℕ) (hm' : 0 < m N ∧ m N ≤ N) :=
    let hn := hm'.1.trans_le hm'.2
    truncated_nonneg hT (h N hn).1 (h N hn).2 (hw N hn) hm'.1 hm'.2
  exact ⟨⟨tendsto_of_truncated hc (fun _ => by positivity) (hm.mono fun N hN => (hl N hN).1),
        fun he => h1 (hs he)⟩,
    ⟨tendsto_of_truncated hc (fun _ => by positivity) (hm.mono fun N hN => (hl N hN).2.1),
        fun he => h2 (hs he)⟩,
    ⟨tendsto_of_truncated hc (fun _ => by positivity) (hm.mono fun N hN => (hl N hN).2.2),
        fun he => h3 (hs he)⟩⟩

/-- An intrinsic formulation in terms of the actual initial entropy. -/
theorem gradient_entropy_iff (hT : 0 < T) (h : ∀ N, 0 < N → A N ∈ Icc 0 1)
    (hw : ∀ N, 0 < N → CompactEntropySolution (particles (A N) T N) (W N) shearBasis
      (shearField singularProfile) 0 lineKernel 1 T)
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    let H := fun N => particleKL (torusVolume 2) (particles (A N) T N 0) (reference 0)
    (Tendsto (fun N => marginalDerivativeError (m N) (W N) shearBasis reference T) atTop (𝓝 0) ↔
      Tendsto (fun N => (m N : ℝ≥0∞)^1 * H N) atTop (𝓝 0)) ∧
    (Tendsto (fun N => euclideanSobolevError (m N) (particles (A N) T N) (W N) shearBasis
      reference T) atTop (𝓝 0) ↔ Tendsto (fun N => (m N : ℝ≥0∞)^2 * H N) atTop (𝓝 0)) ∧
    (Tendsto (fun N => marginalSobolevError (m N) (particles (A N) T N) (W N) shearBasis
      reference T) atTop (𝓝 0) ↔ Tendsto (fun N => (m N : ℝ≥0∞)^3 * H N) atTop (𝓝 0)) := by
  obtain ⟨h₁,h₂,h₃⟩ := gradient_iff_all hT h hw hm
  exact ⟨h₁.trans (entropy_scale_iff hT.le h m 1).symm,
    h₂.trans (entropy_scale_iff hT.le h m 2).symm,
    h₃.trans (entropy_scale_iff hT.le h m 3).symm⟩

end Checks.TwoModes

end JabinWang
