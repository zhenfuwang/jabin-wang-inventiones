import JabinWang.Empirical

/-!
# The empirical pair formula for arbitrary table entries
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {N : ℕ}

/-- Every function restricted to a finite table has a measurable extension. -/
private theorem table_measurable {s : Set X} (hs : s.Finite) (f : X → ℝ) :
    Measurable (s.indicator f) := by
  intro t _
  by_cases h : 0 ∈ t
  · apply MeasurableSet.of_compl
    apply Set.Finite.measurableSet
    refine hs.subset fun x hx => ?_
    by_contra hn
    exact hx (show s.indicator f x ∈ t by rwa [indicator_of_notMem hn])
  · apply Set.Finite.measurableSet
    refine hs.subset fun x hx => ?_
    by_contra hn
    exact h (by simpa only [mem_preimage, indicator_of_notMem hn] using hx)

theorem empirical_support (x : Fin N → X) : ∀ᵐ y ∂empiricalLaw x, y ∈ range x := by
  rw [ae_iff, empiricalLaw, Measure.smul_apply, Measure.finset_sum_apply]
  simp [Measure.dirac_apply]

/-- For positive N, a measurement on the product of two empirical laws
only sees a finite table. No ambient measurability assumption is needed. -/
theorem empirical_pair_eq_any (hN : 0 < N) (x : Fin N → X) (φ : X → X → ℝ) :
    N * (∫ z, uncurry φ z ∂(empiricalLaw x).prod (empiricalLaw x)) = meanInteraction φ x := by
  letI := empirical_probability hN x
  let S := range x ×ˢ range x
  let ψ := curry (S.indicator (uncurry φ))
  have hm : Measurable (uncurry ψ) :=
    table_measurable ((finite_range x).prod (finite_range x)) (uncurry φ)
  have he : uncurry φ =ᵐ[(empiricalLaw x).prod (empiricalLaw x)] uncurry ψ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (empirical_support x),
      Measure.quasiMeasurePreserving_snd.ae (empirical_support x)] with p hp hq
    exact (indicator_of_mem (show p ∈ S from ⟨hp,hq⟩) (uncurry φ)).symm
  have he' (i j : Fin N) : ψ (x i) (x j) = φ (x i) (x j) :=
    indicator_of_mem (show (x i, x j) ∈ S from ⟨mem_range_self _, mem_range_self _⟩) (uncurry φ)
  rw [integral_congr_ae he, empirical_pair_eq hN x hm]
  simp only [meanInteraction, pairSum, he']

end JabinWang
