import JabinWang.GreenCurl
import JabinWang.BoundedKernel

/-!
# The Patlak–Keller–Segel field and the first negative Sobolev condition
-/

namespace JabinWang
namespace KellerSegel

open MeasureTheory Set Filter Vortex SquareGreen
open scoped Real Topology

noncomputable section

variable {R S : Fin 2 → Cell 2 → ℝ} {B C α : ℝ}

/-- A bounded periodic correction. Its divergence need not be a function. -/
structure Remainder (R : Fin 2 → Cell 2 → ℝ) (B : ℝ) : Prop where
  measurable : ∀ i, Measurable (R i)
  periodic : ∀ i, ∀ b : Fin 2 → ℤ, Function.Periodic (R i) (fun j => (b j : ℝ))
  bound : ∀ i x, |R i x| ≤ B

theorem Remainder.nonneg (h : Remainder R B) : 0 ≤ B :=
  (abs_nonneg _).trans (h.bound 0 0)

theorem Remainder.integrable (h : Remainder R B) (i : Fin 2) :
    Integrable (R i) (torusVolume 2) :=
  Integrable.of_bound (h.measurable i).aestronglyMeasurable B (ae_of_all _ (h.bound i))

theorem Remainder.sub (h : Remainder R B) (k : Remainder S C) : Remainder (R - S) (B + C) :=
  ⟨fun i => (h.measurable i).sub (k.measurable i),
    fun i b x => congrArg₂ (· - ·) (h.periodic i b x) (k.periodic i b x),
    fun i x => (abs_sub _ _).trans (add_le_add (h.bound i x) (k.bound i x))⟩

theorem Remainder.div_mem (h : Remainder R B) : NegSobolev (kernelDiv (functionKernel R)) :=
  functionKernel_div_mem h.measurable h.periodic h.nonneg h.bound

/-- On the centered square, the pole in this field is α x / |x|². -/
def field (α : ℝ) (R : Fin 2 → Cell 2 → ℝ) (i : Fin 2) (x : Cell 2) :=
  α * radial i x + R i x

theorem on_square {x : Cell 2} (hx : ∀ j, x j ∈ Ico (-(1 / 2) : ℝ) (1 / 2))
    (α : ℝ) (R : Fin 2 → Cell 2 → ℝ) (i : Fin 2) :
    field α R i x = α * (x i / (x 0 ^ 2 + x 1 ^ 2)) + R i x := by
  simp only [field, radial, displacement_eq hx, squareRadius]

theorem Remainder.lines (h : Remainder R B) (α : ℝ) (i : Fin 2) :
    CoordinateL1 (field α R i) (other i) (|α| * π + B) :=
  ((radial_lines i).const_mul α).add
    (CoordinateL1.of_bound _ (h.measurable i) (h.periodic i) (h.bound i))

theorem Remainder.mean (h : Remainder R B) (α : ℝ) (i : Fin 2) :
    (∫ x, field α R i x ∂torusVolume 2) = ∫ x, R i x ∂torusVolume 2 := by
  unfold field
  rw [integral_add ((radial_lines i).integrable.const_mul α) (h.integrable i),
    integral_const_mul, radial_mean, mul_zero, zero_add]

theorem Remainder.size (h : Remainder R B) (α : ℝ)
    (hm : ∀ i, (∫ x, R i x ∂torusVolume 2) = 0) :
    PotentialSize (functionKernel (field α R)) (2 * (|α| * π + B)) :=
  coordinate_kernel_size (axis := other) (add_nonneg (by positivity) h.nonneg)
    (h.lines α) (fun i => (h.mean α i).trans (hm i))

/-- Rotate the full periodic Biot–Savart kernel clockwise. -/
def regular (α : ℝ) (i : Fin 2) (x : Cell 2) :=
  rotation (other i) * Vortex.lift (correction α (other i)) x

def canonical (α : ℝ) := field α (regular α)

theorem regular_bound (α : ℝ) : ∃ B, Remainder (regular α) B := by
  obtain ⟨B,_,hb⟩ := (isCorrection α).bound
  refine ⟨B, fun i => measurable_const.mul
    (((isCorrection α).regular (other i)).continuous.measurable.comp displacement_measurable),
    fun i b x => congrArg (rotation (other i) * ·) (lift_periodic _ b x), fun i x => ?_⟩
  rw [regular, abs_mul, rotation_abs, one_mul]
  exact hb _ _

theorem regular_mean (α : ℝ) (i : Fin 2) : (∫ x, regular α i x ∂torusVolume 2) = 0 := by
  unfold regular
  rw [integral_const_mul, (isCorrection α).mean, mul_zero]

theorem canonical_mem (α : ℝ) : NegSobolev (functionKernel (canonical α)) := by
  obtain ⟨_,h⟩ := regular_bound α
  exact ⟨_, h.size α (regular_mean α)⟩

theorem canonical_eq (α : ℝ) (x : Cell 2) :
    canonical α 0 x = kernel α 1 x ∧ canonical α 1 x = -kernel α 0 x := by
  simp [canonical, field, regular, kernel, biotSavart, velocity, rotation, other]
  ring

theorem canonical_div (α : ℝ) {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) :
    kernelDiv (functionKernel (canonical α)) () φ =
      2 * π * α * (φ 0 - ∫ x, φ x ∂torusVolume 2) := by
  rw [← kernel_curl α hφ, kernelDiv, Fin.sum_univ_two, curlAction]
  simp only [functionKernel, (canonical_eq α _).1, (canonical_eq α _).2, neg_mul,
    integral_neg]
  ring

theorem Remainder.div_eq (h : Remainder R B) (α : ℝ)
    {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) :
    kernelDiv (functionKernel (field α R)) () φ =
      2 * π * α * (φ 0 - ∫ x, φ x ∂torusVolume 2) +
      kernelDiv (functionKernel (R - regular α)) () φ := by
  obtain ⟨_,k⟩ := regular_bound α
  have he (i : Fin 2) : functionKernel (field α R) i (cellPartial i φ) =
      functionKernel (canonical α) i (cellPartial i φ) +
      functionKernel (R - regular α) i (cellPartial i φ) := by
    have heq (x : Cell 2) :
        field α R i x = canonical α i x + (R - regular α) i x := by
      simp only [field, canonical, Pi.sub_apply]
      ring
    unfold functionKernel
    simp_rw [heq, add_mul]
    exact integral_add ((hφ.partial i).integrable_mul_right (k.lines α i).integrable)
      ((hφ.partial i).integrable_mul_right ((h.sub k).integrable i))
  rw [← canonical_div α hφ]
  simp only [kernelDiv, he, Finset.sum_add_distrib, neg_add]

end

end KellerSegel

end JabinWang
