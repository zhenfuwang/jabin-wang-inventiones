import JabinWang.Theorem4

/-!
# Empirical laws and the diagonal in equation (27)
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
  {φ : X → ℝ} {K : X → X → ℝ}

/-- Each label receives weight 1/N, including coincident observations. -/
noncomputable def empiricalLaw (x : Fin N → X) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

theorem empirical_probability (hN : 0 < N) (x : Fin N → X) :
    IsProbabilityMeasure (empiricalLaw x) := by
  constructor
  rw [empiricalLaw,Measure.smul_apply,Measure.finset_sum_apply]
  simp [ENNReal.inv_mul_cancel (Nat.cast_pos.mpr hN).ne' (ENNReal.natCast_ne_top _)]

theorem integrable_empirical (hN : 0 < N) (x : Fin N → X) (hφ : Measurable φ) :
    Integrable φ (empiricalLaw x) :=
  (integrable_finset_sum_measure.mpr (fun _ _ => integrable_dirac' hφ.stronglyMeasurable
    (by simp))).smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_pos.mpr hN).ne')

theorem integral_empirical (x : Fin N → X) (hφ : Measurable φ) :
    (∫ y, φ y ∂empiricalLaw x) = (∑ i, φ (x i)) / N := by
  rw [empiricalLaw,integral_smul_measure,integral_finset_sum_measure
    (fun i _ => integrable_dirac' hφ.stronglyMeasurable (by simp))]
  simp only [integral_dirac' _ _ hφ.stronglyMeasurable,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,div_eq_inv_mul]

/-- Any jointly measurable real interaction is integrable for a fixed
empirical law, regardless of continuity or bounds on its entries. -/
theorem integrable_empirical_pair (hN : 0 < N) (x : Fin N → X)
    (hK : Measurable (Function.uncurry K)) :
    Integrable (Function.uncurry K) ((empiricalLaw x).prod (empiricalLaw x)) := by
  haveI := empirical_probability hN x
  exact (integrable_prod_iff hK.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun y => integrable_empirical hN x (hK.comp measurable_prodMk_left),
      integrable_empirical hN x hK.norm.stronglyMeasurable.integral_prod_right'.measurable⟩

theorem empirical_pair_eq (hN : 0 < N) (x : Fin N → X) (hK : Measurable (Function.uncurry K)) :
    N * (∫ z, Function.uncurry K z ∂(empiricalLaw x).prod (empiricalLaw x)) = meanInteraction K x := by
  haveI := empirical_probability hN x
  rw [integral_prod _ (integrable_empirical_pair hN x hK),
    integral_empirical _ hK.stronglyMeasurable.integral_prod_right'.measurable]
  have he (i : Fin N) := integral_empirical x (show Measurable (K (x i)) from
    hK.comp measurable_prodMk_left)
  simp only [Function.uncurry,he,← Finset.sum_div]
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold meanInteraction pairSum
  field_simp

end JabinWang
