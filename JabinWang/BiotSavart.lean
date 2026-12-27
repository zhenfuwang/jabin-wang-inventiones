import JabinWang.VortexDivergence
import JabinWang.VortexCorrection

/-!
# The interaction in equation (3)

The regular correction is evaluated on the centered square. The
normalization and divergence conditions are imposed on the correction
alone. Neither a matrix potential nor integrability of the singular
velocity is an input.
-/

namespace JabinWang
open MeasureTheory Real Set

noncomputable def biotSavart (α : ℝ) (R : Fin 2 → Cell 2 → ℝ) (i : Fin 2) (x : Cell 2) :=
  α * Vortex.velocity i x + Vortex.lift (R i) x

theorem biotSavart_on_square (α : ℝ) (R : Fin 2 → Cell 2 → ℝ)
    {x : Cell 2} (hx : ∀ i, x i ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) :
    biotSavart α R 0 x = α * (-(x 1) / (x 0 ^ 2 + x 1 ^ 2)) + R 0 x ∧
    biotSavart α R 1 x = α * (x 0 / (x 0 ^ 2 + x 1 ^ 2)) + R 1 x := by
  simp only [biotSavart, Vortex.lift, Vortex.displacement_eq hx,
    (Vortex.velocity_on_square hx).1, (Vortex.velocity_on_square hx).2, and_self]

namespace Vortex.Correction

variable {R : Fin 2 → Cell 2 → ℝ} {B : ℝ}

theorem lines (h : Correction R) (α : ℝ) (hb : ∀ i x, |lift (R i) x| ≤ B) (i : Fin 2) :
    CoordinateL1 (biotSavart α R i) i (|α| * π + B) :=
  ((velocity_lines i).const_mul α).add (CoordinateL1.of_bound i
    ((h.regular i).continuous.measurable.comp displacement_measurable)
    (lift_periodic _) (hb i))

theorem biot_mean (h : Correction R) (α : ℝ) (i : Fin 2) :
    (∫ x, biotSavart α R i x ∂torusVolume 2) = 0 := by
  unfold biotSavart
  rw [integral_add ((velocity_lines i).integrable.const_mul α)
    (lift_integrable (h.regular i).continuous), integral_const_mul, velocity_mean, h.mean,
    mul_zero, add_zero]

theorem biot_divergence (h : Correction R) (α : ℝ) :
    DivergenceFreeKernel (functionKernel (biotSavart α R)) := by
  intro φ hφ
  have he (i : Fin 2) : functionKernel (biotSavart α R) i (cellPartial i φ) =
      α * functionKernel velocity i (cellPartial i φ) +
        functionKernel (fun j => lift (R j)) i (cellPartial i φ) := by
    simp only [functionKernel, biotSavart, add_mul, mul_assoc]
    rw [integral_add (((hφ.partial i).integrable_mul_right (velocity_lines i).integrable).const_mul α)
      ((hφ.partial i).integrable_mul_right (lift_integrable (h.regular i).continuous)), integral_const_mul]
  have hv := velocity_divergence φ hφ
  have hr := h.solenoidal φ hφ
  rw [kernelDiv, neg_eq_zero] at hv hr
  simp only [kernelDiv, he, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hr, mul_zero, add_zero,
    neg_zero]

theorem biot_size (h : Correction R) (α : ℝ) (hB : 0 ≤ B) (hb : ∀ i x, |lift (R i) x| ≤ B) :
    PotentialSize (functionKernel (biotSavart α R)) (2 * (|α| * π + B)) :=
  coordinate_kernel_size (axis := id) (by positivity) (h.lines α hb) (h.biot_mean α)

theorem biot_norm (h : Correction R) (α : ℝ) (hB : 0 ≤ B) (hb : ∀ i x, |lift (R i) x| ≤ B) :
    kernelNorm (functionKernel (biotSavart α R)) ≤ 2 * (|α| * π + B) :=
  (h.biot_divergence α).norm_eq.trans_le (h.biot_size α hB hb).norm_le

theorem biot_mem (h : Correction R) (α : ℝ) :
    NegSobolev (functionKernel (biotSavart α R)) := by
  obtain ⟨_, hB, hb⟩ := h.bound
  exact ⟨_, h.biot_size α hB hb⟩

theorem biot_integrable (h : Correction R) (α : ℝ) : IntegrableKernel (biotSavart α R) 0 := by
  obtain ⟨_, _, hb⟩ := h.bound
  have hc := h.lines α hb
  exact ⟨fun i => (hc i).measurable, fun i => (hc i).periodic, fun i => (hc i).integrable,
    measurable_const, fun _ _ => rfl, integrable_const _,
    fun φ hφ => by simp [h.biot_divergence α φ hφ]⟩

theorem biot_absolute (h : Correction R) (α : ℝ) (i : Fin 2) : AbsolutePotential (biotSavart α R i) := by
  obtain ⟨_, _, hb⟩ := h.bound
  exact (h.lines α hb i).absolutePotential

end Vortex.Correction
end JabinWang
