import JabinWang.FluidVelocity

/-!
# Testing the singular velocity by bounded measurable observables
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

open Inviscid

variable {ψ r : Cell 2 → ℝ}

/-- A spatial test of the velocity induces a bounded test on vortex locations.
The normalization below is independent of time and particle count. -/
def response (i : Fin 2) (ψ : Cell 2 → ℝ) (y : Cell 2) :=
  ∫ x, biot 1 i (x - y) * ψ x ∂torusVolume 2

def probeBound (i : Fin 2) := 1 + ∫ x, ‖biot 1 i x‖ ∂torusVolume 2

def probe (i : Fin 2) (ψ : Cell 2 → ℝ) (y : Cell 2) :=
  response i ψ y / probeBound i

theorem probeBound_pos (i : Fin 2) : 0 < probeBound i :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg (fun _ => norm_nonneg _))

theorem response_measurable (i : Fin 2) (hψ : Measurable ψ) : Measurable (response i ψ) := by
  have hm : Measurable (Function.uncurry fun y x => biot 1 i (x - y) * ψ x) :=
    (((biot_integrable 1).measurable i).comp (measurable_snd.sub measurable_fst)).mul
      (hψ.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem probe_measurable (i : Fin 2) (hψ : Measurable ψ) : Measurable (probe i ψ) :=
  (response_measurable i hψ).div_const _

theorem probe_bound (i : Fin 2) (hb : ∀ x, |ψ x| ≤ 1) (y : Cell 2) :
    |probe i ψ y| ≤ 1 := by
  have hk := (biot_integrable 1).density i
  rw [probe, abs_div, abs_of_pos (probeBound_pos i), div_le_one (probeBound_pos i)]
  have he : (∫ x, ‖biot 1 i (x - y)‖ ∂torusVolume 2) = ∫ x, ‖biot 1 i x‖ ∂torusVolume 2 := by
    simpa only [sub_eq_add_neg] using
      integral_cell_shift (f := fun x => ‖biot 1 i x‖) (fun b x => congrArg norm
        (hk.periodic b x)) (-y)
  rw [← Real.norm_eq_abs, response]
  refine (norm_integral_le_of_norm_le (hk.right y).norm ?_).trans ?_
  · exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  rw [he, probeBound]
  linarith

theorem response_pair (i : Fin 2) (hψ : Measurable ψ) (hb : ∀ x, |ψ x| ≤ 1)
    (hr : Integrable r (torusVolume 2)) :
    (∫ y, r y * response i ψ y ∂torusVolume 2) =
    ∫ x, flow 1 r i x * ψ x ∂torusVolume 2 := by
  have hi : Integrable (fun z : Cell 2 × Cell 2 => biot 1 i (z.1 - z.2) * r z.2 * ψ z.1)
      ((torusVolume 2).prod (torusVolume 2)) :=
    (convolution_L1_pair ((biot_integrable 1).density i) hr).mul_of_top_left
      (memLp_top_of_bound (hψ.comp measurable_fst).aestronglyMeasurable 1
        (ae_of_all _ fun z => hb z.1))
  unfold response flow cellConvolution
  simp only [← integral_const_mul, ← integral_mul_const]
  symm
  rw [integral_integral_swap hi]
  simp only [mul_assoc, mul_left_comm (r _)]

theorem response_mean (i : Fin 2) (hψ : Measurable ψ) (hb : ∀ x, |ψ x| ≤ 1) :
    (∫ y, response i ψ y ∂torusVolume 2) = 0 := by
  have he (x : Cell 2) : flow 1 (fun _ => 1) i x = 0 := by
    simp only [flow, cellConvolution, mul_one, integral_cell_sub
      ((biot_integrable 1).periodic i) x, biot_mean]
  simpa only [he, one_mul, zero_mul, integral_zero] using
    response_pair i hψ hb (integrable_const (1 : ℝ))

end

end Fluid

end JabinWang
