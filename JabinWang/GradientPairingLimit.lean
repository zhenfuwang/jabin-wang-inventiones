import JabinWang.GradientPairing

/-!
# Weak gradient tests with two varying factors
-/

namespace JabinWang

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U : Ultrafilter ι} {q : ι → State μ J} {B C R : ℝ}

/-- A fixed bounded derivative of a test function may be included in
the pairing with a varying bounded coefficient. -/
theorem GradientPairing.small_mul (h : GradientPairing U q) (j : J)
    {b : ι → Ω → ℝ} {g : Ω → ℝ} (hg : MemLp g ⊤ μ)
    (hC : 0 ≤ C) (hm : ∀ i, MemLp (b i) ⊤ μ) (hb : ∀ i, ∀ᵐ x ∂μ, |b i x| ≤ C)
    (hl : Tendsto (fun i => ∫ x, |b i x| ∂μ) U (𝓝 0)) :
    Tendsto (fun i => ∫ x, (q i).w j x * (b i x * g x) ∂μ) U (𝓝 0) := by
  obtain ⟨f,he,_,D,hD⟩ := bounded_version hg
  have ha : ∀ᵐ x ∂μ, |g x| ≤ |D| := he.mono fun x hx => by
    rw [hx]
    exact (hD x).trans (le_abs_self D)
  have hi (i : ι) : MemLp (fun x => b i x * g x) ⊤ μ := hg.mul' (hm i)
  refine h.small j (mul_nonneg hC (abs_nonneg D)) hi (fun i => ?_) ?_
  · filter_upwards [hb i,ha] with x hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hC
  have ht : Tendsto (fun i => (∫ x, |b i x| ∂μ) * |D|) U (𝓝 0) := by
    simpa only [zero_mul] using hl.mul_const |D|
  refine squeeze_zero (fun i => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_) ht
  rw [← integral_mul_const]
  refine integral_mono_ae ((hi i).integrable le_top).abs
    (((hm i).integrable le_top).abs.mul_const _) ?_
  filter_upwards [ha] with x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

end Existence

end JabinWang
