import Checks.Empirical
import JabinWang.Theorem4Borel

/-!
# An unbounded perturbation supported on a countable set of columns
-/

namespace JabinWang

open MeasureTheory Set Filter Function BorelRows
open scoped ENNReal Topology

namespace Checks.Spikes

open Empirical
open scoped Classical

/-- All exceptional columns lie strictly inside the fundamental interval. -/
noncomputable def point (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

noncomputable def kernel (a : ℝ) (f : ℝ → ℝ) (x z : ℝ) : ℝ :=
  if z ∈ range point then f x * z⁻¹ else diagonal a x z

variable {f : ℝ → ℝ} {a : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NoAtoms μ]

theorem measurable (a : ℝ) (hf : Measurable f) : Measurable (uncurry (kernel a f)) :=
  Measurable.ite ((countable_range point).measurableSet.preimage measurable_snd)
    ((hf.comp measurable_fst).mul measurable_snd.inv) (diagonal_measurable a)

theorem centered (a : ℝ) (hf : ∫ x, f x ∂μ = 0) :
    DoubleCentered μ (kernel a f) := by
  constructor
  · intro z
    by_cases hz : z ∈ range point
    · simp only [kernel, if_pos hz, integral_mul_const, hf, zero_mul]
    · simpa only [kernel, if_neg hz] using (diagonal_centered μ a).1 z
  · intro x
    refine (integral_congr_ae ?_).trans ((diagonal_centered μ a).2 x)
    filter_upwards [(countable_range point).ae_notMem μ] with z hz
    exact if_neg hz

theorem infinite_row (a : ℝ) {x : ℝ} (hx : f x ≠ 0) :
    envelope (kernel a f) x = ⊤ := by
  by_contra hn
  have hp := abs_pos.mpr hx
  obtain ⟨n, hn'⟩ := exists_nat_gt (rowSup (kernel a f) x / |f x|)
  have h := bound (lt_top_iff_ne_top.mpr hn) (point n)
  rw [kernel, if_pos (mem_range_self n), point, inv_inv, abs_mul,
    abs_of_nonneg (show 0 ≤ (n : ℝ) + 2 by positivity)] at h
  nlinarith [(div_lt_iff₀ hp).mp hn']

theorem invisible (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (a : ℝ) (f : ℝ → ℝ) :
    uncurry (kernel a f) =ᵐ[μ.prod μ] uncurry (diagonal a) := by
  filter_upwards [(measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    ((countable_range point).ae_notMem μ)] with z hz
  exact if_neg hz

/-- Every positive particle count sees precisely the diagonal contribution. -/
theorem partition (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (a : ℝ)
    (hf : Measurable f) {N : ℕ} (hN : 0 < N) :
    partitionFunction μ (kernel a f) N = Real.exp a := by
  have h : ∀ᵐ x ∂μ, kernel a f x x = diagonal a x x + 0 := by
    filter_upwards [(countable_range point).ae_notMem μ] with x hx
    rw [kernel, if_neg hx, add_zero]
  rw [partitionFunction_diagonal_shift hN (measurable a hf) (diagonal_measurable a)
    (invisible μ a f) h, (diagonal_partition μ a hN).2, Real.exp_zero, mul_one]

end Checks.Spikes

end JabinWang
