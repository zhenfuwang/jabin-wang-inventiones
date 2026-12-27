import Examples.FirstOrderChaos
import JabinWang.Theorem1W1Growing

/-!
# Weak gradient convergence beyond the second-order hypotheses
-/

namespace JabinWang

open MeasureTheory Real Set Filter Checks
open scoped ENNReal Topology

namespace Examples.FirstOrderChaos

variable {T : ℝ} {m : ℕ → ℕ}

/-- The law is given explicitly. No auxiliary gradient data are needed
to obtain a family of witnesses. -/
theorem gradients_exist (hT : 0 < T) :
    ∃ w : ∀ N, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2),
      ∀ N, 0 < N → CompactEntropySolution (law T N) (w N) shearBasis
        (shearField singularProfile) 0 lineKernel (viscosity N) T := by
  have hex (N) (hn : 0 < N) := ((assumptions hT).2.2.2 N hn).1
  unfold EntropySolution at hex
  choose! w hw using hex
  exact ⟨w, hw⟩

/-- The same family works for all three notions of gradient convergence,
with no restriction to a preferred representative of the gradient. -/
theorem gradients (hT : 0 < T)
    {w : ∀ N, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ N, 0 < N → CompactEntropySolution (law T N) (w N) shearBasis
      (shearField singularProfile) 0 lineKernel (viscosity N) T)
    (hp : ∀ᶠ N in atTop, 0 < m N) :
    let r := Lacunary.density 1
    (Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
      Tendsto (fun N => marginalDerivativeError (m N) (w N) shearBasis r T) atTop (𝓝 0)) ∧
    (Tendsto (fun N => (m N : ℝ)^2 / N) atTop (𝓝 0) →
      Tendsto (fun N => euclideanSobolevError (m N) (law T N) (w N) shearBasis r T)
        atTop (𝓝 0)) ∧
    (Tendsto (fun N => (m N : ℝ)^3 / N) atTop (𝓝 0) →
      Tendsto (fun N => marginalSobolevError (m N) (law T N) (w N) shearBasis r T)
        atTop (𝓝 0)) := by
  obtain ⟨hr, _, heq, h⟩ := assumptions hT
  exact corollary1_w1_sobolev_growing hT (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current 1).1 hr heq.compact lower hw (by norm_num : (0:ℝ) ≤ 8/49)
    (by norm_num : (0:ℝ) ≤ 1/4) (fun N hn => (h N hn).2.2) (fun N _ => (square N).le)
    (fun N hn => (h N hn).2.1) hp

end Examples.FirstOrderChaos

end JabinWang
