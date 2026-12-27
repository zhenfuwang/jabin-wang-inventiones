import JabinWang.VortexStream
import JabinWang.VortexParts
import JabinWang.SkewPotential

/-!
# Distributional solenoidality at the vortex pole

The unrotated field is the gradient of the logarithmic stream function.
Testing on the centered square checks both the singularity and the seam.
The rotated gradient has zero distributional divergence.
-/

namespace JabinWang.Vortex
open MeasureTheory Set Real

private theorem log_derivative {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    HasDerivAt (fun t => log (t ^ 2 + a ^ 2) / 2) (s / (s ^ 2 + a ^ 2)) s := by
  have hp : 0 < s ^ 2 + a ^ 2 := by positivity
  convert ((((hasDerivAt_id' s).fun_pow 2).add_const (a ^ 2)).log hp.ne').div_const 2 using 1
  ring

theorem stream_partial (j : Fin 2) : TorusPartial stream (radial j) j := by
  apply partial_of_sections (n := 1) j stream_integrable (radial_lines j).integrable
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (other_ne j)
  have he : ∀ᵐ a ∂volume.restrict (Ico (0 : ℝ) 1), centered a ≠ 0 :=
    ae_restrict_of_ae centered_ne_zero
  have ha := (torus_projection l).quasiMeasurePreserving.ae he
  filter_upwards [ha] with y hy
  let a := centered (y l)
  have hb : a ≠ 0 := hy
  refine ⟨fun s => log (s ^ 2 + a ^ 2) / 2, fun s => s / (s ^ 2 + a ^ 2),
    log_derivative hb, continuous_id.div (by fun_prop) (fun s => by dsimp; positivity),
    by simp only [neg_sq], fun s => ?_, fun s => ?_⟩
  · rw [stream, radius_split j, ← hl]
    simp only [displacement, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, a]
  · rw [radial, radius_split j, ← hl]
    simp only [displacement, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, a]

theorem radial_mean (i : Fin 2) : (∫ x, radial i x ∂torusVolume 2) = 0 := by
  have ht : PeriodicTest (fun _ : Cell 2 => (1 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  simpa [cellPartial] using stream_partial i _ ht

theorem velocity_mean (i : Fin 2) : (∫ x, velocity i x ∂torusVolume 2) = 0 := by
  simp only [velocity, integral_const_mul, radial_mean, mul_zero]

theorem velocity_action (i : Fin 2) {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) :
    functionKernel velocity i φ =
      -(rotation i * ∫ x, stream x * cellPartial (other i) φ x ∂torusVolume 2) := by
  simp only [functionKernel, velocity, mul_assoc, integral_const_mul,
    stream_partial (other i) _ hφ, mul_neg]

theorem velocity_divergence : DivergenceFreeKernel (functionKernel velocity) := by
  intro φ hφ
  rw [kernelDiv, Fin.sum_univ_two, velocity_action 0 (hφ.partial 0), velocity_action 1 (hφ.partial 1)]
  simp only [show other 0 = 1 from rfl, show other 1 = 0 from rfl, hφ.mixed_partial 0 1]
  simp [rotation]

theorem velocity_size : PotentialSize (functionKernel velocity) (2 * π) :=
  coordinate_kernel_size (axis := id) pi_pos.le velocity_lines velocity_mean

theorem velocity_norm : kernelNorm (functionKernel velocity) ≤ 2 * π :=
  velocity_divergence.norm_eq.trans_le velocity_size.norm_le

theorem velocity_integrable : IntegrableKernel velocity 0 :=
  ⟨fun i => (velocity_lines i).measurable, fun i => (velocity_lines i).periodic,
    fun i => (velocity_lines i).integrable, measurable_const, fun _ _ => rfl,
    integrable_const _, fun φ hφ => by simp [velocity_divergence φ hφ]⟩

end JabinWang.Vortex
