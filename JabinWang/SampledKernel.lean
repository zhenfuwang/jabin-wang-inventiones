import JabinWang.BorelRowRate
import JabinWang.Theorem3AE

/-!
# A measurable representative for the two laws sampled by a particle interaction
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace SampledRows

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ ψ χ : X → X → ℝ}

/-- Distinct labels sample the product law. Equal labels sample the diagonal.
All assertions are about those two measures, including when the law has atoms. -/
structure Agreement (μ : Measure X) (φ ψ : X → X → ℝ) : Prop where
  pair : uncurry φ =ᵐ[μ.prod μ] uncurry ψ
  self : ∀ᵐ x ∂μ, φ x x = ψ x x

theorem Agreement.trans (h : Agreement μ φ ψ) (h' : Agreement μ ψ χ) : Agreement μ φ χ :=
  ⟨h.pair.trans h'.pair, h.self.and h'.self |>.mono fun _ hx => hx.1.trans hx.2⟩

/-- The two a.e. measurability assumptions give a common Borel
representative by using the sum of the two sampling measures. -/
theorem representative [StandardBorelSpace X] (hp : AEMeasurable (uncurry φ) (μ.prod μ))
    (hd : AEMeasurable (fun x => φ x x) μ) :
    ∃ ψ, Measurable (uncurry ψ) ∧ Agreement μ φ ψ := by
  let D : X → X × X := fun x => (x,x)
  have hD : MeasurableEmbedding D :=
    (measurable_id.prodMk measurable_id).measurableEmbedding
      (fun _ _ h => congrArg Prod.fst h)
  have h := hp.add_measure ((hD.aemeasurable_map_iff (g := uncurry φ)).mpr hd)
  obtain ⟨h₁, h₂⟩ := ae_add_measure_iff.mp h.ae_eq_mk
  exact ⟨curry (h.mk _), h.measurable_mk, h₁, ae_of_ae_map hD.measurable.aemeasurable h₂⟩

/-- The two cancellations may be given outside separate null sets. -/
structure Centered (μ : Measure X) (φ : X → X → ℝ) : Prop where
  column : ∀ᵐ z ∂μ, ∫ x, φ x z ∂μ = 0
  row : ∀ᵐ x ∂μ, ∫ z, φ x z ∂μ = 0

theorem centered_of_all (h : DoubleCentered μ φ) : Centered μ φ :=
  ⟨ae_of_all μ h.1, ae_of_all μ h.2⟩

variable [IsProbabilityMeasure μ]

theorem Centered.congr (h : Centered μ φ) (h' : Agreement μ φ ψ) : Centered μ ψ := by
  have he : ∀ᵐ p ∂μ.prod μ, φ p.2 p.1 = ψ p.2 p.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h'.pair
  constructor
  · filter_upwards [h.column, Measure.ae_ae_of_ae_prod he] with z hz he'
    exact (integral_congr_ae (show (fun x => φ x z) =ᵐ[μ] (fun x => ψ x z) from he')).symm.trans hz
  · filter_upwards [h.row, Measure.ae_ae_of_ae_prod h'.pair] with x hx he'
    exact (integral_congr_ae (show φ x =ᵐ[μ] ψ x from he')).symm.trans hx

end SampledRows

end JabinWang
