import JabinWang.GreenParts

/-!
# Distributional curl of the periodic Biot–Savart kernel
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open Vortex MeasureTheory
open scoped Topology Real ContDiff

noncomputable section

variable {x : Cell 2} {z : ℂ} {s : ℝ}


variable {φ : Cell 2 → ℝ}

/-- The scalar curl paired with a smooth periodic test. -/
def curlAction (u : Fin 2 → Cell 2 → ℝ) (φ : Cell 2 → ℝ) : ℝ :=
  functionKernel u 0 (cellPartial 1 φ) - functionKernel u 1 (cellPartial 0 φ)

private theorem curl_vanishing (α : ℝ) (hφ : PeriodicTest φ) (h0 : φ 0 = 0) :
    curlAction (kernel α) φ = -(2 * π * α) * ∫ x, φ x ∂torusVolume 2 := by
  have he (x : Cell 2) : Vortex.lift (fluxDeriv α 0) x * φ x +
      Vortex.lift (fluxDeriv α 1) x * φ x = -(2 * π * α) * φ x := by
    rw [← add_mul]
    exact congrArg (· * φ x) (fluxDeriv_add α (displacement_mem x))
  have ht := integral_add (fluxDeriv_integrable α hφ h0 0)
    (fluxDeriv_integrable α hφ h0 1)
  simp only [he, integral_const_mul, flux_parts α hφ h0, flux_kernel,
    show other 0 = 1 from rfl, show other 1 = 0 from rfl,
    show rotation 1 = 1 by simp [rotation], show rotation 0 = -1 from rfl,
    one_mul, neg_mul, integral_neg] at ht
  rw [neg_mul, ht]
  unfold curlAction functionKernel
  ring

/-- The distributional curl contains a Dirac mass and the uniform
background of the same total mass. The parameter α multiplies x⊥/|x|². -/
theorem kernel_curl (α : ℝ) (hφ : PeriodicTest φ) :
    curlAction (kernel α) φ = 2 * π * α * (φ 0 - ∫ x, φ x ∂torusVolume 2) := by
  let g := fun x => φ x - φ 0
  have hg : PeriodicTest g := ⟨hφ.1.sub contDiff_const, fun b x => by
    unfold g; rw [hφ.2 b x]⟩
  have hp (j : Fin 2) : cellPartial j g = cellPartial j φ := by
    funext x
    rw [cellPartial, cellPartial,
      show fderiv ℝ g x = _ from ((hφ.1.differentiable (by simp) x).hasFDerivAt.sub_const
        (φ 0)).fderiv]
  have he := curl_vanishing α hg (by simp [g])
  have hc : curlAction (kernel α) g = curlAction (kernel α) φ := by
    rw [curlAction, hp, hp, curlAction]
  rw [hc] at he
  unfold g at he
  rw [integral_sub hφ.integrable (integrable_const _), integral_const,
    measureReal_univ_eq_one, one_smul] at he
  rw [he]
  ring

/-- The interaction normalized by circulation, with no free correction. -/
def biot (Γ : ℝ) := kernel (Γ / (2 * π))

theorem biot_curl (Γ : ℝ) (hφ : PeriodicTest φ) :
    curlAction (biot Γ) φ = Γ * (φ 0 - ∫ x, φ x ∂torusVolume 2) := by
  rw [biot, kernel_curl _ hφ, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]

theorem biot_divergence (Γ : ℝ) : DivergenceFreeKernel (functionKernel (biot Γ)) :=
  kernel_divergence _

theorem biot_integrable (Γ : ℝ) : IntegrableKernel (biot Γ) 0 :=
  (isCorrection _).biot_integrable _

theorem biot_mean (Γ : ℝ) (i : Fin 2) : (∫ x, biot Γ i x ∂torusVolume 2) = 0 :=
  kernel_mean _ _

theorem biot_odd (Γ : ℝ) (i : Fin 2) (x : Cell 2) : biot Γ i (-x) = -biot Γ i x :=
  kernel_odd _ _ _

end

end SquareGreen

end JabinWang
