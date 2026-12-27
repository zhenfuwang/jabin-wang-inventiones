import Checks.LacunaryWeighted
import JabinWang.Theorem1W1GradientLimit

/-!
# Sobolev chaos for explicit data beyond the inverse particle count regime
-/

namespace JabinWang

open MeasureTheory Real Set Filter Checks Checks.Lacunary.Slow
open scoped ENNReal Topology

namespace Examples.GrowingGradients

variable {T : ℝ}

theorem growing : Tendsto order atTop atTop ∧ (∀ N, 0 < N → 0 < order N ∧ order N ≤ N) :=
  ⟨order_limit, fun N hn => ⟨order_positive N, order_le hn⟩⟩

/-- Both errors exceed every fixed multiple of 1/N eventually. -/
theorem slow_inputs (hT : 0 < T) (S : ℝ) :
    ∀ᶠ (N : ℕ) in atTop, ENNReal.ofReal (S / (N : ℝ)) < error T N ∧
      S / N < (1 - diffusivity N)^2 :=
  beyond_rate hT.le S

theorem existence (hT : 0 < T) :
    ∃ w : ∀ N, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2),
      ∀ N, CompactEntropySolution (law T N) (w N) shearBasis (shearField singularProfile)
        0 lineKernel (diffusivity N) T := by
  have he (N) := (solves hT N).1
  unfold EntropySolution at he
  choose w hw using he
  exact ⟨w,hw⟩

/-- The closed-time marginal, its full weak gradient and even the sum
of all the coordinate errors converge on the same growing blocks. -/
theorem convergence (hT : 0 < T)
    {w : ∀ N, Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ N, 0 < N → CompactEntropySolution (law T N) (w N) shearBasis
      (shearField singularProfile) 0 lineKernel (diffusivity N) T) :
    let r := Lacunary.density 1
    Tendsto (fun N => intervalMarginalError (order N) (law T N) r T) atTop (𝓝 0) ∧
    Tendsto (fun N => marginalDerivativeError (order N) (w N) shearBasis r T) atTop (𝓝 0) ∧
    Tendsto (fun N => euclideanSobolevError (order N) (law T N) (w N) shearBasis r T)
      atTop (𝓝 0) ∧
    Tendsto (fun N => marginalSobolevError (order N) (law T N) (w N) shearBasis r T)
      atTop (𝓝 0) ∧
    TendstoUniformlyOn (fun N s => (order N : ℝ)^3 *
      fisherIntegral (law T N) (w N) shearBasis r s) (fun _ => 0) atTop (Icc 0 T) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hr := Lacunary.reference zero_le_one T
  have heq := (Lacunary.equation zero_le_one hT.le).compact
  have hF := (singularShear_current 1).1
  have hs := scale_condition hT.le
  obtain ⟨h₁,h₂,h₃⟩ := corollary1_w1_gradient_limit hT zero_lt_one
    (by norm_num : (0:ℝ) < 1/2) e lineKernel_mem lineKernel_solenoidal.div_mem hF hr heq hw
    (Eventually.of_forall fun N => (solves hT N).2.2) order
  exact ⟨(selected_limit hT).2,h₁ (hs.mono (by decide)),h₂ (hs.mono (by decide)),h₃ hs,
    corollary1_w1_weighted_information hT zero_lt_one (by norm_num : (0:ℝ) < 1/2)
      e lineKernel_mem lineKernel_solenoidal.div_mem hF hr heq hw hs⟩

end Examples.GrowingGradients

end JabinWang
