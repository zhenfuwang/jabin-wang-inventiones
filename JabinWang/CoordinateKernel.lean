import JabinWang.CoordinateDecomposition
import JabinWang.BoundedKernel

/-!
# Kernels controlled by coordinate integrals

A zero-mean periodic vector field with uniformly bounded L¹ sections
has a bounded matrix potential. The choice of slicing direction may
depend on the row. The same criterion controls the absolute values in
the ordinary particle products.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {f g : Cell d → ℝ} {j : Fin d} {B C : ℝ}
  {K : Fin d → Cell d → ℝ}

namespace CoordinateL1

theorem of_bound (j : Fin d) (hm : Measurable f)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun l => (b l : ℝ)))
    (hb : ∀ x, |f x| ≤ B) : CoordinateL1 f j B := by
  have hi (x : Cell d) : Integrable (coordinateSection f j x) (volume.restrict (Ico 0 1)) :=
    Integrable.of_bound (hm.comp (measurable_update x)).aestronglyMeasurable B
      (ae_of_all _ fun s => hb (Function.update x j s))
  refine ⟨hm, hp, hi, fun x => ?_⟩
  refine (integral_mono (hi x).norm (integrable_const B) (fun s => hb _)).trans_eq ?_
  simp

theorem const_mul (h : CoordinateL1 f j B) (a : ℝ) :
    CoordinateL1 (fun x => a * f x) j (|a| * B) := by
  refine ⟨h.measurable.const_mul a, fun b x => congrArg (a * ·) (h.periodic b x),
    fun x => (h.lines x).const_mul a, fun x => ?_⟩
  simp only [coordinateSection, norm_mul, Real.norm_eq_abs, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.bound x) (abs_nonneg _)

theorem add (h : CoordinateL1 f j B) (h' : CoordinateL1 g j C) :
    CoordinateL1 (fun x => f x + g x) j (B + C) := by
  refine ⟨h.measurable.add h'.measurable,
    fun b x => congrArg₂ (· + ·) (h.periodic b x) (h'.periodic b x),
    fun x => (h.lines x).add (h'.lines x), fun x => ?_⟩
  refine (integral_mono ((h.lines x).add (h'.lines x)).norm
    ((h.lines x).norm.add (h'.lines x).norm) (fun _ => norm_add_le _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (h.lines x).norm (h'.lines x).norm]
  exact add_le_add (h.bound x) (h'.bound x)

end CoordinateL1

theorem coordinate_kernel_size {axis : Fin d → Fin d} (hB : 0 ≤ B)
    (h : ∀ i, CoordinateL1 (K i) (axis i) B)
    (hz : ∀ i, (∫ x, K i x ∂torusVolume d) = 0) :
    PotentialSize (functionKernel K) (2 * B) := by
  choose V hm hp hb he using fun i => (h i).potential
  refine ⟨by positivity, V, ?_, fun i j => ⟨hm i j, hp i j, ae_of_all _ fun x => ?_⟩⟩
  · intro i φ hφ
    simpa only [functionKernel, hz, zero_mul, zero_sub] using he i φ hφ
  · simpa only [hz, abs_zero, add_zero] using hb i j x

end JabinWang
