import JabinWang.GreenCurl
import JabinWang.CellL1Convolution

/-!
# The torus Biot–Savart law for signed L¹ vorticity
-/

namespace JabinWang
namespace SquareGreen

open Complex Filter Set
open MeasureTheory Inviscid
open scoped Topology Real ENNReal

noncomputable section

variable {x : Cell 2} {z : ℂ} {s : ℝ}


variable {φ ω : Cell 2 → ℝ}

/-- Velocity induced by a signed vorticity on a single unit cell. -/
def flow (Γ : ℝ) (ω : Cell 2 → ℝ) (i : Fin 2) := cellConvolution (biot Γ i) ω

theorem flow_integrable (Γ : ℝ) (hω : Integrable ω (torusVolume 2)) (i : Fin 2) :
    Integrable (flow Γ ω i) (torusVolume 2) :=
  convolution_L1 ((biot_integrable Γ).density i) hω

theorem flow_mean (Γ : ℝ) (hω : Integrable ω (torusVolume 2)) (i : Fin 2) :
    (∫ x, flow Γ ω i x ∂torusVolume 2) = 0 := by
  rw [flow, convolution_L1_mean ((biot_integrable Γ).density i) hω, biot_mean, zero_mul]

theorem flow_periodic (Γ : ℝ) (ω : Cell 2 → ℝ) (i : Fin 2) (b : Fin 2 → ℤ) :
    Function.Periodic (flow Γ ω i) (fun j => (b j : ℝ)) := by
  intro x
  unfold flow cellConvolution
  simp only [add_sub_right_comm x _ _, (biot_integrable Γ).periodic i b _]

theorem flow_divergence (Γ : ℝ) (hω : Integrable ω (torusVolume 2)) :
    DivergenceFreeKernel (functionKernel (flow Γ ω)) := by
  intro φ hφ
  unfold kernelDiv functionKernel flow
  exact (convolution_L1_divergence (biot_integrable Γ) hω hφ).symm.trans
    (by simp [cellConvolution])

theorem shifted_curl (Γ : ℝ) (hφ : PeriodicTest φ) (y : Cell 2) :
    (∫ x, biot Γ 0 (x - y) * cellPartial 1 φ x ∂torusVolume 2) -
    (∫ x, biot Γ 1 (x - y) * cellPartial 0 φ x ∂torusVolume 2) =
      Γ * (φ y - ∫ x, φ x ∂torusVolume 2) := by
  have he := biot_curl Γ (hφ.shift y)
  unfold curlAction functionKernel at he
  simp only [cellPartial_shift, zero_add, integral_cell_shift hφ.2 y] at he
  rw [((biot_integrable Γ).density 0).shift_test (hφ.partial 1),
    ((biot_integrable Γ).density 1).shift_test (hφ.partial 0)]
  exact he

/-- The vorticity is recovered up to its spatial average. -/
theorem flow_curl (Γ : ℝ) (hω : Integrable ω (torusVolume 2)) (hφ : PeriodicTest φ) :
    curlAction (flow Γ ω) φ =
      Γ * ∫ x, (ω x - ∫ y, ω y ∂torusVolume 2) * φ x ∂torusVolume 2 := by
  have hk := biot_integrable Γ
  unfold curlAction functionKernel flow
  rw [convolution_L1_pairing (hk.density 0) hω (hφ.partial 1),
    convolution_L1_pairing (hk.density 1) hω (hφ.partial 0),
    ← integral_sub (convolution_L1_inner (hk.density 0) hω (hφ.partial 1))
      (convolution_L1_inner (hk.density 1) hω (hφ.partial 0))]
  simp only [← sub_mul, shifted_curl Γ hφ, mul_assoc Γ]
  rw [integral_const_mul]
  simp only [sub_mul, mul_comm (φ _)]
  rw [integral_sub (hφ.integrable_mul_right hω) (hω.const_mul _),
    integral_sub (hφ.integrable_mul_right hω) (hφ.integrable.const_mul _),
    integral_const_mul, integral_const_mul, mul_comm (∫ x, φ x ∂torusVolume 2)]

/-- The statement following (3), for any p ≥ 1 including infinity. -/
theorem biot_savart_law (Γ : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hω : MemLp ω p (torusVolume 2)) :
    (∀ i, Integrable (flow Γ ω i) (torusVolume 2)) ∧
    (∀ i, (∫ x, flow Γ ω i x ∂torusVolume 2) = 0) ∧
    DivergenceFreeKernel (functionKernel (flow Γ ω)) ∧
    ∀ ψ, PeriodicTest ψ → curlAction (flow Γ ω) ψ =
      Γ * ∫ x, (ω x - ∫ y, ω y ∂torusVolume 2) * ψ x ∂torusVolume 2 := by
  have hi := hω.integrable hp
  exact ⟨flow_integrable Γ hi, flow_mean Γ hi, flow_divergence Γ hi, fun _ => flow_curl Γ hi⟩

end

end SquareGreen

end JabinWang
