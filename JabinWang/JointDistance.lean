import JabinWang.MarginalTest
import JabinWang.TensorMarginal
import JabinWang.IncompressibleChaos

/-!
# Contraction from the entire particle law to any ordered marginal
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N j : ℕ} {p q : (Fin N → X) → ℝ} {r : X → ℝ}

local notation "ν" => Measure.pi (fun _ : Fin N => μ)

theorem marginalDensity_l1_le (a : Fin j ↪ Fin N) (hp : Measurable p) (hq : Measurable q)
    (hm : (∫ x, p x ∂ν) = 1) (hn : (∫ x, q x ∂ν) = 1) :
    eLpNorm (marginalDensity μ a p - marginalDensity μ a q) 1 (Measure.pi fun _ => μ) ≤
      eLpNorm (p - q) 1 ν := by
  have hi := integrable_of_integral_eq_one (marginalDensity_mass a hm)
  have hi' := integrable_of_integral_eq_one (marginalDensity_mass a hn)
  obtain ⟨φ,hφ,hb,he⟩ := l1_sign_test (measurable_marginalDensity μ a hp)
    (measurable_marginalDensity μ a hq) hi hi'
  have h : BoundedObservable φ := ⟨hφ,1,hb⟩
  rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (hi.sub hi'),
    he,marginalDensity_test a hm h,marginalDensity_test a hn h]
  exact l1_test_le (integrable_of_integral_eq_one hm) (integrable_of_integral_eq_one hn)
    (hφ.comp (measurePreserving_projection μ a).measurable) fun _ => hb _

theorem marginalError_le_joint (j : ℕ) (hp : Measurable p) (hm : (∫ x, p x ∂ν) = 1)
    (hr : Measurable r) (hn : (∫ x, r x ∂μ) = 1) :
    marginalError μ j p r ≤ eLpNorm (p - productDensity N r) 1 ν := by
  refine iSup_le fun a => ?_
  rw [← marginalDensity_product a hn]
  exact marginalDensity_l1_le a hp (measurable_productDensity N hr) hm (integral_productDensity N hn)

/-- A direct estimate of the full joint distance using unnormalized
entropy. In particular the right side has no factor of N. -/
theorem joint_uniform_le (hN : 0 < N) (hp : Measurable p)
    (hn : ∀ᵐ x ∂ν, 0 ≤ p x) (hm : (∫ x, p x ∂ν) = 1) :
    eLpNorm (p - fun _ => (1 : ℝ)) 1 ν ≤ (2 * absoluteKL ν p) ^ (1 / 2 : ℝ) := by
  have hh := particleKL_pinsker hN hn hm hp (r := fun _ => 1)
    (fun _ => one_pos) measurable_const (by simp)
  have he : productDensity N (fun _ : X => (1 : ℝ)) = fun _ => 1 := by
    funext x
    simp [productDensity]
  rw [particleKL,he,mul_assoc,ENNReal.mul_div_cancel (by positivity) (by finiteness)] at hh
  exact le_sqrt_of_sq_le hh

end JabinWang
