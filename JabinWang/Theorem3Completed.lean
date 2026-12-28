import JabinWang.SampledKernel

/-!
# Theorem 3 with measurability for the completed sampling laws
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

open SampledRows

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {φ : X → X → ℝ} {B : ℝ} {N : ℕ}

/-- Equation (22), including integrability. One can choose the kernel on
the product and the diagonal up to null sets of the respective measures. -/
theorem theorem3_completed (hp : AEMeasurable (uncurry φ) (μ.prod μ))
    (hd : AEMeasurable (fun x => φ x x) μ) (hB : 0 ≤ B)
    (hb : ∀ᵐ u ∂μ.prod μ, |φ u.1 u.2| ≤ B) (hs : ∀ᵐ x ∂μ, |φ x x| ≤ B)
    (hc : ∀ᵐ z ∂μ, ∫ y, φ z y ∂μ = 0)
    (hsmall : B < 1 / (2 * Real.exp 1)) (a : Fin N) :
    let W := fun x : Fin N → X => Real.exp ((1 / (N : ℝ)) *
      ∑ i, ∑ j, φ (x a) (x i) * φ (x a) (x j))
    Integrable W (Measure.pi fun _ => μ) ∧
      (∫ x, W x ∂(Measure.pi fun _ => μ)) ≤ theorem3Constant B := by
  obtain ⟨u, hm, he⟩ := representative hp hd
  have hub : ∀ᵐ p ∂μ.prod μ, |u p.1 p.2| ≤ B := by
    filter_upwards [hb, he.pair] with p h e
    exact (congrArg abs (show φ p.1 p.2 = u p.1 p.2 from e)).symm.trans_le h
  have hus : ∀ᵐ x ∂μ, |u x x| ≤ B := by
    filter_upwards [hs, he.self] with x h e
    rwa [← e]
  have huc : ∀ᵐ z ∂μ, ∫ y, u z y ∂μ = 0 := by
    filter_upwards [hc, Measure.ae_ae_of_ae_prod he.pair] with z h e
    exact (integral_congr_ae (show φ z =ᵐ[μ] u z from e)).symm.trans h
  obtain ⟨ψ, hψ, hψb, hψc, h₁, h₂⟩ := exists_bounded_centered_version hm hB hub hus huc
  have ha := he.trans (show Agreement μ u ψ from ⟨h₁, h₂⟩)
  have hs' : Real.exp 1 * B < 1 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)).mp hsmall
    linarith
  have heq : (fun x => Real.exp (interactionEnergy φ a x)) =ᵐ[Measure.pi fun _ => μ]
      (fun x => Real.exp (interactionEnergy ψ a x)) :=
    (interactionEnergy_congr_ae ha.pair ha.self a).mono fun _ hx => congrArg Real.exp hx
  have h := theorem3_eq22 hψ hB (ae_of_all _ fun _ => hψb _ _)
    (ae_of_all _ fun _ => hψb _ _) (ae_of_all μ hψc) hsmall a
  dsimp only
  simp_rw [← interactionEnergy_eq_double_sum] at h ⊢
  exact ⟨(interactionEnergy_exp_bound hψ hB hψb hψc hs' a).1.congr heq.symm,
    (integral_congr_ae heq).trans_le h⟩

end JabinWang
