import JabinWang.MarginalKL
import JabinWang.TensorObservation

/-!
# Certified entropy lower bounds from a single label of an exchangeable particle law
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} {p : (Fin N → X) → ℝ} {q r : X → ℝ}

variable {φ : X → ℝ}

/-- An exchangeable law need not be a tensor product. Its average
relative entropy controls each individual label through (12). -/
theorem ExchangeableDensity.label_observation (h : ExchangeableDensity μ p) (i : Fin N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hmp : Measurable p)
    (hr : ∀ y, 0 < r y) (hmr : Measurable r) (hn : ∫ y, r y ∂μ = 1)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal (((∫ x, p x * φ (x i) ∂Measure.pi fun _ => μ) -
      ∫ y, r y * φ y ∂μ) ^ 2 / 2) ≤ particleKL μ p r := by
  let a : Fin 1 ↪ Fin N := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  let θ (x : Fin 1 → X) := φ (x 0)
  have hθ : Measurable θ := hφ.comp (measurable_pi_apply _)
  have hb' (x) : |θ x| ≤ 1 := hb (x 0)
  have ha := h.marginalKL_le (by decide : 0 < 1) a hp hm hmp hr hmr hn
  rw [particleKL, Nat.cast_one, div_one] at ha
  have hu := densityKL_observation (marginalDensity_nonneg a hp) (marginalDensity_mass a hm)
    (r := productDensity 1 r) (fun x => Finset.prod_pos fun j _ => hr (x j))
    (measurable_productDensity 1 hmr) (integral_productDensity 1 hn) hθ hb'
  have he : (∫ y, productDensity 1 r y * θ y ∂Measure.pi fun _ => μ) =
      ∫ y, r y * φ y ∂μ := by
    have hx (y : Fin 1 → X) : productDensity 1 r y * θ y =
        ∏ j, r (y j) * φ (y j) := by simp [productDensity,θ]
    simp_rw [hx]
    rw [integral_fintype_prod_eq_pow (f := fun x => r x * φ x), Fintype.card_fin, pow_one]
  rw [he, marginalDensity_test a hm (show BoundedObservable θ from ⟨hθ,1,hb'⟩)] at hu
  exact hu.trans ha

/-- Comparing a common exchangeable particle law with two reference
products gives a necessary condition on the reference expectations. -/
theorem ExchangeableDensity.reference_gap {a b : ℝ} (h : ExchangeableDensity μ p)
    (hN : 0 < N) (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (hmp : Measurable p)
    (hq : ∀ y, 0 < q y) (hmq : Measurable q) (hq' : ∫ y, q y ∂μ = 1)
    (hr : ∀ y, 0 < r y) (hmr : Measurable r) (hr' : ∫ y, r y ∂μ = 1)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (hkq : particleKL μ p q ≤ ENNReal.ofReal a) (hkr : particleKL μ p r ≤ ENNReal.ofReal b) :
    ((∫ x, q x * φ x ∂μ) - ∫ x, r x * φ x ∂μ) ^ 2 ≤ 4 * (a + b) := by
  let i : Fin N := ⟨0,hN⟩
  have h₁ := (ENNReal.ofReal_le_ofReal_iff ha).mp
    ((h.label_observation i hp hm hmp hq hmq hq' hφ hb).trans hkq)
  have h₂ := (ENNReal.ofReal_le_ofReal_iff hb').mp
    ((h.label_observation i hp hm hmp hr hmr hr' hφ hb).trans hkr)
  nlinarith only [h₁,h₂,sq_nonneg (2 * (∫ x, p x * φ (x i) ∂Measure.pi fun _ => μ) -
    (∫ x, q x * φ x ∂μ) - ∫ x, r x * φ x ∂μ)]

end JabinWang
