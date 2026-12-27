import JabinWang.PartitionCoefficient
import JabinWang.PartitionSeries
import Mathlib.Data.Nat.Choose.Cast

/-!
# A quantitative partition limit for doubly centered measurable interactions
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {g : X → ℝ} {B : ℝ} {N p q : ℕ}

/-- The limit is determined by the integrals on full support at order p. -/
noncomputable def partitionLimit (μ : Measure X) (K : X → X → ℝ) : ℝ :=
  ∑' p, partitionCoefficient μ K p

noncomputable def partitionRate (r : ℝ) : ℝ :=
  (2 + 2 * r + 8 * r ^ 2) / (1 - r) ^ 3

theorem partitionRate_hasSum {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) :
    HasSum (fun p : ℕ => (6 * (p : ℝ) ^ 2 + 2) * r ^ p) (partitionRate r) := by
  have hu : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  have h₂ := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hu).mul_left 12
  have h₁ := (hasSum_coe_mul_geometric_of_norm_lt_one hu).mul_left 18
  have h₀ := (hasSum_geometric_of_norm_lt_one hu).mul_left 10
  convert (h₂.sub h₁).sub h₀ using 1
  · ext p
    simp only [Nat.cast_choose_two,Nat.cast_add,Nat.cast_ofNat]
    ring
  · have hn := (sub_pos.mpr hs).ne'
    unfold partitionRate
    norm_num
    field_simp
    ring

variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
  (hlp : LpGrowth μ g B)

include hK hc hg hb hlp

variable (hB : 0 ≤ B) (hsmall : 4 * Real.exp 1 ^ 2 * B < 1)
include hB hsmall

theorem partitionLimit_summable :
    Summable (fun p => |partitionCoefficient μ K p|) := by
  have h := (hasSum_geometric_of_lt_one (by positivity) hsmall).summable.mul_left 2
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (partitionCoefficient_le hK hc hg hb hlp hB) h

theorem partitionLimit_hasSum : HasSum (partitionCoefficient μ K) (partitionLimit μ K) := by
  have hu := partitionLimit_summable hK hc hg hb hlp hB hsmall
  exact (summable_abs_iff.mp hu).hasSum

/-- A uniform error bound with no continuity or symmetry of the kernel.
The sampling law may have atoms. -/
theorem partitionFunction_rate (hN : 0 < N) :
    |partitionFunction μ K N - partitionLimit μ K| ≤
      partitionRate (4 * Real.exp 1 ^ 2 * B) / N := by
  have ht := ((partitionFunction_series hK hc hg hb hlp hB hsmall hN).sub
    (partitionLimit_hasSum hK hc hg hb hlp hB hsmall)).mul_left (N : ℝ)
  have hu := partitionRate_hasSum (by positivity) hsmall
  have he := partitionCoefficient_error hK hc hg hb hlp hB hN
  have hb' (p : ℕ) :
      |N * ((∫ x : Fin N → X, meanInteraction K x ^ p ∂Measure.pi fun _ => μ)
        / p.factorial - partitionCoefficient μ K p)| ≤
          (6 * (p : ℝ) ^ 2 + 2) * (4 * Real.exp 1 ^ 2 * B) ^ p := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact he p
  have hh := abs_le.mpr ⟨hasSum_le (fun p => (abs_le.mp (hb' p)).1) hu.neg ht,
    hasSum_le (fun p => (abs_le.mp (hb' p)).2) ht hu⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] at hh
  rwa [le_div_iff₀ (Nat.cast_pos.mpr hN),mul_comm]

end JabinWang
