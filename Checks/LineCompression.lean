import Checks.Lemma4
import Checks.HeatObservation
import JabinWang.PeriodicWaves
import JabinWang.KernelAddition
import JabinWang.Lemma3Sobolev

/-!
# A singular force with a smooth nonzero divergence
-/

namespace JabinWang
open MeasureTheory Filter Set Real FirstOrder
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.Compression
noncomputable section


open Jump Waves

def smooth : Fin 2 → Cell 2 → ℝ := fun j => if j = 1 then sine 1 else 0

def force : KernelDistribution 2 := functionKernel smooth + lineKernel

def compression (x : Cell 2) := k * cosine 1 x

theorem smooth_test (j : Fin 2) : PeriodicTest (smooth j) := by
  by_cases hj : j = 1
  · simpa [smooth,hj] using sine_test (1 : Fin 2)
  simp only [smooth,hj,↓reduceIte]
  exact ⟨contDiff_const,fun _ _ => rfl⟩

theorem smooth_mean (j : Fin 2) : (∫ x, smooth j x ∂torusVolume 2) = 0 := by
  by_cases hj : j = 1 <;> simp [smooth,hj,sine_mean]

theorem smooth_bound (j : Fin 2) (x) : |smooth j x| ≤ 1 := by
  by_cases hj : j = 1 <;> simp [smooth,hj,sine_bound]

theorem member : NegSobolev force := by
  refine NegSobolev.add ?_ lineKernel_mem
  choose V hm hp hb ht using fun j =>
    exists_periodic_primitive zero_le_one (smooth_test j).1.continuous.measurable
      (smooth_test j).2 (smooth_bound j) (smooth_mean j)
  exact ⟨1,zero_le_one,V,ht,fun i j => ⟨hm i j,hp i j,ae_of_all _ (hb i j)⟩⟩

theorem singular : ¬ ∃ f, KernelDensity force 0 f := by
  rintro ⟨f,hf⟩
  refine lineKernel_not_integrable ⟨f,hf.integrable,fun φ hφ => ?_⟩
  simpa [force,functionKernel,smooth] using hf.action φ hφ

theorem test : PeriodicTest compression :=
  ⟨contDiff_const.mul (cosine_test 1).1,fun b x =>
    congrArg (k * ·) ((cosine_test (1 : Fin 2)).2 b x)⟩

theorem bound : ∀ᵐ x ∂torusVolume 2, |compression x| ≤ k := by
  refine ae_of_all _ fun x => ?_
  rw [compression,abs_mul,abs_of_pos k_pos]
  exact mul_le_of_le_one_right k_pos.le (cosine_bound 1 x)

theorem density : KernelDensity (kernelDiv force) () compression := by
  refine ⟨test.1.continuous.measurable,test.2,test.integrable,fun φ hφ => ?_⟩
  rw [force,lineKernel_solenoidal.div_add _ hφ]
  have hp := (sine_test (1 : Fin 2)).parts hφ 1
  simp only [sine_partial,↓reduceIte] at hp
  simpa [kernelDiv,Fin.sum_univ_two,functionKernel,smooth,compression] using hp.symm

end
end Checks.Compression
end JabinWang
