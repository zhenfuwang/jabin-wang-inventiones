import Checks.DiffusionSlab
import Checks.DiffusionLine
import JabinWang.Theorem1W1NoninteractingLimit

/-!
# Sharp gradient criteria with zero initial relative entropy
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


/-- A single nonuniform heat solution has exact thresholds for all
three errors. The initial laws agree, and the particle diffusivities
are arbitrary positive numbers, with no convergence assumption. -/
theorem gradient_iff (hT : 0 < T) (hσ : 0 < σ) (hν : ∀ N, 0 < N → 0 < ν N)
    (hw : ∀ N, 0 < N → CompactEntropySolution (heatParticles N (ν N) T) (W N) shearBasis
      (shearField singularProfile) 0 lineKernel (ν N) T)
    (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    (Tendsto (fun N => marginalDerivativeError (m N) (W N) shearBasis (heatProfile σ) T)
       atTop (𝓝 0) ↔ Tendsto (fun N => (m N:ℝ)^1 * (σ - ν N)^2) atTop (𝓝 0)) ∧
    (Tendsto (fun N => euclideanSobolevError (m N) (heatParticles N (ν N) T) (W N)
       shearBasis (heatProfile σ) T) atTop (𝓝 0) ↔
       Tendsto (fun N => (m N:ℝ)^2 * (σ - ν N)^2) atTop (𝓝 0)) ∧
    (Tendsto (fun N => marginalSobolevError (m N) (heatParticles N (ν N) T) (W N)
       shearBasis (heatProfile σ) T) atTop (𝓝 0) ↔
       Tendsto (fun N => (m N:ℝ)^3 * (σ - ν N)^2) atTop (𝓝 0)) := by
  obtain ⟨B,hr⟩ := regularity hT.le hσ
  have hc := constant_pos (σ+1) hT
  let H := fun N => particleKL (torusVolume 2) (heatParticles N (ν N) T 0) (heatProfile σ 0)
  have hs {j : ℕ} (ht : Tendsto (fun N => (m N:ℝ)^j * (σ - ν N)^2) atTop (𝓝 0)) :
      NoninteractingScale m j H σ ν :=
    ⟨hm.mono fun _ h => h.1, by simp [H, heatParticles_initial _ hT.le], ht⟩
  have h (N) (hn : 0 < N) := estimates hT hσ (hν N hn) hn (hw N hn)
  have hg : ∀ᶠ N in atTop, GradientSlab (heatParticles N (ν N) T) (W N) shearBasis T :=
    (eventually_gt_atTop 0).mono fun N hn => (h N hn).joint
  obtain ⟨h₁,h₂,h₃⟩ := corollary1_w1_noninteracting_gradient_limit hT hσ
    (by norm_num : (0:ℝ) < 1/2) (EuclideanSpace.basisFun (Fin 2) ℝ)
    (singularShear_current 1).1 hr (flux_zero hT hσ) (ν := ν)
    (fun N hn => heatParticles_solution N hT (hν N hn)) hg
    (Eventually.of_forall fun N => symmetric N (ν N) T) m
  have hl (N : ℕ) (hm' : 0 < m N ∧ m N ≤ N) :=
    let hn := hm'.1.trans_le hm'.2
    lower hT hσ (hν N hn) le_rfl (h N hn) hm'.1 hm'.2
  exact ⟨⟨tendsto_of_truncated_sqrt hc (fun _ => by positivity) (hm.mono fun N hN => (hl N hN).1),
        fun he => h₁ (hs he)⟩,
    ⟨tendsto_of_truncated_sqrt hc (fun _ => by positivity) (hm.mono fun N hN => (hl N hN).2.1),
        fun he => h₂ (hs he)⟩,
    ⟨tendsto_of_truncated_sqrt hc (fun _ => by positivity) (hm.mono fun N hN => (hl N hN).2.2),
        fun he => h₃ (hs he)⟩⟩

end Checks.DiffusionGradient

end JabinWang
