import Checks.SkewSelected
import Checks.LacunaryHessian
import JabinWang.Theorem1Skew

/-!
# Two singular drifts and a first-order reference in the entropy bound
-/

namespace JabinWang

namespace Checks.SkewStrip

open MeasureTheory Filter Set Inviscid Skew StripCollision
open scoped ENNReal RealInnerProductSpace

noncomputable section

/-- The coefficient of the singular interaction is exactly 3/4. The
ordinary field is not square integrable, the additional field has no
density, and the first-order reference fails the Sobolev assumption
of Theorem 1. Both estimates hold for the actual laws at every time. -/
theorem lacunary {N : ℕ} {σ τ T : ℝ} (hN : 0 < N) (hT : 0 < T)
    (hσ : 0 < σ) (hle : σ ≤ τ) :
    let q := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := Lacunary.density σ
    let M := FirstOrder.coefficient q r 0 T σ τ (1/2)
    let H := fun t => particleKL (torusVolume 2) (q t) (r t)
    (¬ MemLp (shearField singularProfile) 2 (torusVolume 2)) ∧
    (¬ ∃ v : Cell 2 → ℝ, Integrable v (torusVolume 2) ∧
      ∀ φ, PeriodicTest φ → potentialKernel strip.coeff 0 φ = ∫ x, v x * φ x ∂torusVolume 2) ∧
    (¬ TorusReference r T (1/2)) ∧
    QuadraticEstimate q q r r lineKernel T σ τ (1/2) ∧
    ∀ s ∈ Icc 0 T, H s ≤ ENNReal.ofReal (Real.exp (M * (3/4) * s)) *
      (H 0 + 1/N + ENNReal.ofReal (M * (1 + s * (1 + (1/2)^2)) * |σ - τ|)) := by
  intro q r M H
  have hτ := hσ.trans_le hle
  have hc : (0 : ℝ) < 1/2 := by norm_num
  obtain ⟨v,p,w,h⟩ := theorem1_skew_w1 hN hT hσ hle hc (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem (singularShear_current N).1
    (Lacunary.reference hσ.le T) (reference hσ.le hT.le) ⟨0,particles hN hT hτ⟩
  obtain ⟨hb,hu⟩ := h.continuous hT hτ (Lacunary.continuous hσ.le).continuousOn
    (fun _ _ => continuousOn_const)
  refine ⟨(lineKernel_theorem1 hN hT hσ).1,singular,
    Lacunary.not_torus hσ.le hT le_rfl (Set.left_mem_Ici),hb,fun s hs => ?_⟩
  have ha := hu s hs
  rw [FirstOrder.extendedUpper,lineKernel_norm,
    show (1:ℝ)/2 + (1/2)^2 = 3/4 by norm_num] at ha
  exact ha

theorem recovered {N : ℕ} {σ T : ℝ} (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) :
    Theorem1 (N := N) (fun _ _ => 1) (fun _ _ => 1) shearBasis (shearField singularProfile)
      0 lineKernel T σ σ 1 := by
  have h := lineKernel_theorem1 hN hT hσ
  exact theorem1_from_skew hN hT hσ le_rfl zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem (singularShear_current N).1
    (uniform_reference 2 T) (referenceExponent_mem 2) h.2.1 ⟨0,h.2.2.1.toCompactEntropySolution⟩

end

end Checks.SkewStrip

end JabinWang
