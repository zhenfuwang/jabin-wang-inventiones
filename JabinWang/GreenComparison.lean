import JabinWang.GreenIndicators
import JabinWang.GreenPeriodicComparison

/-!
# Comparison of transverse occupation measures under bounded transport
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Metric Concentration

/-- A fixed multiple of cell volume absorbs the contribution from
points away from the singularity. -/
def cover (τ : Measure (Cell m)) (A D : ℝ) :=
  ENNReal.ofReal A • torusVolume m + ENNReal.ofReal D • τ

theorem cover_integrable {g : Cell m → ℝ}
    (hg : Integrable g (torusVolume m)) (ht : Integrable g τ) (A D : ℝ) :
    Integrable g (cover τ A D) :=
  (hg.smul_measure ENNReal.ofReal_ne_top).add_measure (ht.smul_measure ENNReal.ofReal_ne_top)

theorem le_cover_of_test [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (ha : μ ≪ torusVolume m) (hb : τ ≪ torusVolume m) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h : ∀ u, PeriodicTest u → (∀ y, 0 ≤ u y) →
      (∫ y, u y ∂μ) ≤ A * (∫ y, u y ∂torusVolume m) + D * (∫ y, u y ∂τ)) :
    μ ≤ cover τ A D := by
  refine Measure.le_iff.mpr fun S hS => ?_
  obtain ⟨f,hf,hn,ht⟩ := indicator_tests hS
  have he := le_of_tendsto_of_tendsto' (ht μ ha)
    (((ht (torusVolume m) Measure.AbsolutelyContinuous.rfl).const_mul A).add
      ((ht τ hb).const_mul D)) fun n => h _ (hf n) (hn n)
  have hw := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (mul_nonneg hA measureReal_nonneg) (mul_nonneg hD measureReal_nonneg),
    ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hD] at hw
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hw
  simpa only [cover,Measure.add_apply,Measure.smul_apply,smul_eq_mul] using hw

/-- Any pair of bounded transverse transports starting at the same
probability measure have comparable occupation, up to a volume term.
The coefficients are uniform over the entire class. -/
theorem comparison {σ' B' T' : ℝ} (hm : 1 < m)
    (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hσ' : 0 < σ') (hB' : 0 ≤ B') (hT' : 0 ≤ T') :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ (ν μ τ : Measure (Cell m))
      [IsProbabilityMeasure ν] [IsFiniteMeasure μ] [IsFiniteMeasure τ],
      μ ≪ torusVolume m → τ ≪ torusVolume m →
      Transport ν μ σ B T → Transport ν τ σ' B' T' → μ ≤ cover τ A D := by
  obtain ⟨D,hD,he⟩ := charge_comparison hm hσ hB hT hσ' hB' hT'
  have hA := div_pos hD (floorMass_pos hm)
  refine ⟨_,_,hA,hD,?_⟩
  intro ν μ τ _ _ _ ha hb h h'
  exact le_cover_of_test ha hb hA.le hD.le fun _ => test_comparison hm hD.le (he ν μ τ h h')

end Shear.Green

end

end JabinWang
