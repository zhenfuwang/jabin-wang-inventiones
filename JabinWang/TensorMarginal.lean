import JabinWang.MarginalError
import JabinWang.TensorKL

/-!
# Exact marginals of independent laws

Formula (7) gives a tensor power pointwise, with no exceptional set
of observed configurations. Thus the normalized inequality (12)
is an equality for every nonempty selection, even at infinite KL.
-/

namespace JabinWang
open MeasureTheory Function
open scoped Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {N k : ℕ} {p r : X → ℝ}

theorem productDensity_exchangeable (μ : Measure X) (p : X → ℝ) (N : ℕ) :
    ExchangeableDensity μ (productDensity N p) := by
  intro e
  exact ae_of_all _ fun x => Equiv.prod_comp e fun i => p (x i)

theorem split_productDensity (a : Fin k ↪ Fin N) (p : X → ℝ)
    (y : Fin k → X) (z : {i // i ∉ Set.range a} → X) :
    productDensity N p ((splitParticles a).symm (y, z)) =
      productDensity k p y * ∏ i, p (z i) := by
  let x := (splitParticles a).symm (y, z)
  have he : splitParticles a x = (y, z) := MeasurableEquiv.apply_symm_apply _ _
  have h₁ : (fun i => x (splitLabels a (.inl i))) = y := congrArg Prod.fst he
  have h₂ : (fun i => x (splitLabels a (.inr i))) = z := congrArg Prod.snd he
  change (∏ i, p (x i)) = _
  rw [← Equiv.prod_comp (splitLabels a) (fun i => p (x i)), Fintype.prod_sum_type]
  simp only [show ∀ i, x (splitLabels a (.inl i)) = y i from congrFun h₁,
    show ∀ i, x (splitLabels a (.inr i)) = z i from congrFun h₂, productDensity]

variable [IsProbabilityMeasure μ]

theorem marginalDensity_product (a : Fin k ↪ Fin N) (hm : ∫ x, p x ∂μ = 1) :
    marginalDensity μ a (productDensity N p) = productDensity k p := by
  funext y
  simp only [marginalDensity, split_productDensity, integral_const_mul]
  rw [integral_fintype_prod_eq_prod (fun _ : {i // i ∉ Set.range a} => p)]
  simp [hm]

theorem particleKL_tensor_marginal (a : Fin k ↪ Fin N) (hk : 0 < k)
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hr : ∀ᵐ x ∂μ, 0 < r x)
    (hm : ∫ x, p x ∂μ = 1) (hn : ∫ x, r x ∂μ = 1) :
    particleKL μ (marginalDensity μ a (productDensity N p)) r =
      particleKL μ (productDensity N p) r := by
  have hN : 0 < N := (a ⟨0, hk⟩).pos
  rw [marginalDensity_product a hm, particleKL_tensor hk hp hr hm hn,
    particleKL_tensor hN hp hr hm hn]

end JabinWang
