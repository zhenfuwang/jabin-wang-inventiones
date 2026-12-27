import JabinWang.LogSinePotential

/-!
# A bounded divergence potential for the Laplacian of the logarithmic example
-/

namespace JabinWang
namespace LogSine

open MeasureTheory Set Real Vortex Waves
open scoped ENNReal NNReal ContDiff

noncomputable section

/-- Only the horizontal derivative of the unbounded summand of the
force enters its divergence. It is uniformly integrable on vertical lines. -/
def source (x : Cell 2) := radial 0 x * cosine 0 x + (-k) * potential x

def lineBound : ℝ := 1 * π + |-k| * (2 * k)

theorem source_partial : TorusPartial singular source 0 := by
  have he : source = fun x =>
      radial 0 x * cosine 0 x + stream x * cellPartial 0 (cosine 0) x := by
    ext x
    simp [source, potential, cosine_partial]
    ring
  rw [he]
  exact (stream_partial 0).mul_test stream_integrable (radial_lines 0).integrable (cosine_test 0)

theorem source_lines : CoordinateL1 source 1 lineBound :=
  ((radial_lines 0).mul_test (cosine_test 0) (cosine_bound 0)).add
    ((CoordinateL1.of_bound 1 potential_measurable potential_periodic potential_bound).const_mul (-k))

theorem source_mean : (∫ x, source x ∂torusVolume 2) = 0 := by
  have ht : PeriodicTest (fun _ : Cell 2 => (1 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  simpa [cellPartial] using source_partial _ ht

theorem divergence_formula {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) :
    kernelDiv (gradientDistribution potential) () φ =
      kernelDiv (functionKernel regular) () φ + k * ∫ x, source x * φ x ∂torusVolume 2 := by
  have he : functionKernel force 0 (cellPartial 0 φ) =
      functionKernel regular 0 (cellPartial 0 φ) +
      k * ∫ x, singular x * cellPartial 0 φ x ∂torusVolume 2 := by
    simp only [functionKernel, force, ↓reduceIte, add_mul, mul_assoc]
    rw [integral_add ((hφ.partial 0).integrable_mul_right (regular_lines 0 0).integrable)
      (((hφ.partial 0).integrable_mul_right singular_integrable).const_mul k), integral_const_mul]
  have hm : functionKernel force 1 (cellPartial 1 φ) =
      functionKernel regular 1 (cellPartial 1 φ) := by
    simp [functionKernel, force]
  rw [kernelDiv, Fin.sum_univ_two, action _ (hφ.partial 0), action _ (hφ.partial 1),
    he, hm, source_partial φ hφ, kernelDiv, Fin.sum_univ_two]
  ring

/-- Absorb the unbounded summand via a primitive of its derivative. -/
theorem divergence_size :
    PotentialSize (kernelDiv (gradientDistribution potential)) (k + k * (2 * lineBound)) := by
  have hB := source_lines.nonneg
  have hk := k_pos
  obtain ⟨V, hm, hp, hb, he⟩ := source_lines.potential
  simp only [source_mean, abs_zero, add_zero, zero_mul, zero_sub] at hb he
  let U := fun i x => regular i x + k * V i x
  have hU (i : Fin 2) : Measurable (U i) :=
    (regular_lines i 0).measurable.add ((hm i).const_mul k)
  have hper (i : Fin 2) (b : Fin 2 → ℤ) :
      Function.Periodic (U i) (fun j => (b j : ℝ)) := by
    intro x
    simp only [U, (regular_lines i 0).periodic b x, hp i b x]
  have hsize (i : Fin 2) (x : Cell 2) : |U i x| ≤ k + k * (2 * lineBound) := by
    refine (abs_add_le _ _).trans (add_le_add (regular_bound i x) ?_)
    rw [abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (hb _ _) hk.le
  refine ⟨by positivity, fun _ => U, ?_, fun _ i => ⟨hU i, hper i, ae_of_all _ (hsize i)⟩⟩
  rintro ⟨⟩ φ hφ
  have hpart (i : Fin 2) :
      (∫ x, U i x * cellPartial i φ x ∂torusVolume 2) =
        functionKernel regular i (cellPartial i φ) +
        k * ∫ x, V i x * cellPartial i φ x ∂torusVolume 2 := by
    have hi : Integrable (V i) (torusVolume 2) :=
      Integrable.of_bound (hm i).aestronglyMeasurable _ (ae_of_all _ (hb i))
    simp only [functionKernel, U, add_mul, mul_assoc]
    rw [integral_add ((hφ.partial i).integrable_mul_right (regular_lines i 0).integrable)
      (((hφ.partial i).integrable_mul_right hi).const_mul k), integral_const_mul]
  rw [divergence_formula hφ, he φ hφ, kernelDiv]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem divergence_mem : NegSobolev (kernelDiv (gradientDistribution potential)) :=
  ⟨_, divergence_size⟩

end

end LogSine

end JabinWang
