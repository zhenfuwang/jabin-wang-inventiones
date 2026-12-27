import Checks.VortexHeat
import Checks.VanishingHeat
import JabinWang.SmoothScore
import JabinWang.DelortSpatial
import JabinWang.VortexOdd

/-!
# A stationary, nonuniform solution of (2) for the odd branch

The vortex has nonzero convolution, neither component belongs to L²,
and the reference is the static first vertical Fourier mode. The
spatial interaction estimate applies to every joint law of finite
relative entropy on the same torus.
-/

namespace JabinWang.Checks.VortexHeat
open MeasureTheory Set Real Vortex Inviscid

theorem inviscid (t : ℝ) :
    PointwiseReferenceEquation K 0 0 (heatProfile 0) shearBasis 0 t := by
  refine ae_of_all _ fun s => ae_of_all _ fun x => ?_
  have hd : DivergenceFreeKernel K := (cutoff_correction 1).biot_divergence 1
  rw [heat_equation, VanishingHeat.stationary s, hd _ (((heat_reference zero_lt_one 0).slice 0).reflect x)]
  simp [Fin.sum_univ_two, heat_horizontal, vertical zero_lt_one]

theorem odd_estimate :
    let r := heatProfile 1 0
    let V := fluctuation (cutoffKernel 1) 0 r (logScore r)
    0 < kernelConvolution K 0 r point ∧
    (∀ i, ¬ MemLp (cutoffKernel 1 i) 2 (torusVolume 2)) ∧
    ∃ C, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ ρ : (Fin N → Cell 2) → ℝ,
      EntropyEndpoint (Measure.pi fun _ => torusVolume 2) ρ (productDensity N r) →
      (∫ x, ρ x ∂Measure.pi fun _ => torusVolume 2) = 1 →
      Integrable (fun x => ρ x * meanInteraction V x) (Measure.pi fun _ => torusVolume 2) ∧
      |pairAverage (torusVolume 2) ρ V| ≤ C * (particleEntropy (torusVolume 2) ρ r + 1 / N) := by
  intro r V
  have hr := heat_reference zero_lt_one 0
  have ht := hr.slice 0
  have hp (x) : 0 < r x := lt_of_lt_of_le (by norm_num) (hr.lower 0 (by simp) x)
  have hm := hr.mass 0 (by simp)
  have hc := cutoff_correction 1
  obtain ⟨B, hB, _, hs⟩ := smooth_moments ht hp hm
  have hb : PairBounds (cutoffKernel 1) 0 r (logScore r) 1 0 B :=
    ⟨zero_le_one, le_rfl, hB, by simp, Or.inr ⟨by simpa using cutoff_velocity 1, hs⟩⟩
  refine ⟨horizontal zero_lt_one 0, fun i => hc.not_memLp one_ne_zero i le_rfl,
    coefficient 2 B, coefficient_pos _ hB, fun N hN ρ he ht' => ?_⟩
  have hh := hb.spatial (smooth_slice ht hp hm) (hc.biot_integrable 1) hN he ht'
  exact ⟨hh.1, by simpa only [add_zero, mul_one] using hh.2.2⟩

end JabinWang.Checks.VortexHeat
