import JabinWang.ShearTiltedThreshold
import JabinWang.BoundedKernel
import Checks.ShearExposure

/-!
# A compressible interaction parallel to the singular shear
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section

def longitudinal (i : Fin 4) (x : Cell 4) := if i = 0 then cosine 0 x else 0

def interaction := functionKernel longitudinal

theorem longitudinal_test (i : Fin 4) : PeriodicTest (longitudinal i) := by
  by_cases h : i = 0
  · simpa only [longitudinal,h,if_pos] using (cosine_test (0 : Fin 4))
  have hz : longitudinal i = fun _ => 0 := funext fun _ => if_neg h
  rw [hz]
  exact ⟨contDiff_const,fun _ _ => rfl⟩

theorem longitudinal_mean (i : Fin 4) : (∫ x, longitudinal i x ∂torusVolume 4) = 0 := by
  by_cases h : i = 0 <;> simp [longitudinal,h,cosine_mean]

theorem longitudinal_bound (i : Fin 4) (x) : |longitudinal i x| ≤ 1 := by
  unfold longitudinal
  split
  · exact cosine_bound _ _
  simp

theorem admissible_kernel :
    NegSobolev interaction ∧ NegSobolev (kernelDiv interaction) ∧
      Parallel (m := 3) interaction := by
  have hm (i : Fin 4) := (longitudinal_test i).1.continuous.measurable
  have hp (i : Fin 4) := (longitudinal_test i).2
  refine ⟨functionKernel_mem hm hp zero_le_one longitudinal_bound longitudinal_mean,
    functionKernel_div_mem hm hp zero_le_one longitudinal_bound,?_⟩
  intro j hj φ _
  simp [interaction,functionKernel,longitudinal,hj]

theorem compression : kernelDiv interaction () (sine 0) = -(k / 2) := by
  have hp : FiniteEntropyDensity (torusVolume 3) (fun _ => 1) :=
    ⟨ae_of_all _ fun _ => zero_le_one,by simp,by simp⟩
  have hh : (∫ x, cosine 0 x * cosine 0 x ∂torusVolume 4) = 1 / 2 := by
    simpa only [one_mul] using transverse_square measurable_const hp
  rw [kernelDiv,Finset.sum_eq_single 0]
  · simp only [interaction,functionKernel,longitudinal,if_pos,sine_partial,
      mul_left_comm _ k,integral_const_mul,hh]
    ring
  · intro i _ hi
    simp [interaction,functionKernel,longitudinal,hi]
  simp

theorem compressible : ¬ DivergenceFreeKernel interaction := by
  intro h
  have he := h _ (sine_test 0)
  rw [compression] at he
  linarith [k_pos]

end

end Checks.ShearBoundary

end JabinWang
