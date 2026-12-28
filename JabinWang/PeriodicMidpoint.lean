import JabinWang.PeriodicReverseTest
import JabinWang.EntropyGap

/-!
# A quantitative midpoint estimate on the configuration torus
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {C D : ℝ → Axis N d → ℝ} {μ : ℝ → Config N d → ℝ}
  {B ε : ℝ}

noncomputable def halfSum {X : Type*} (p q : X → ℝ) (x : X) := (p x + q x)/2

noncomputable def blend {X : Type*} (ρ μ : ℝ → X → ℝ) (s : ℝ) := halfSum (ρ s) (μ s)

theorem halfSum_mass (hp : (∫ x, p x ∂base N d) = 1) (hq : (∫ x, q x ∂base N d) = 1) :
    (∫ x, halfSum p q x ∂base N d) = 1 := by
  unfold halfSum
  rw [integral_div,integral_add (integrable_of_integral_eq_one hp)
    (integrable_of_integral_eq_one hq),hp,hq]
  norm_num

theorem halfSum_test (hp : Integrable p (base N d)) (hq : Integrable q (base N d))
    (hf : JointPeriodicTest φ) :
    (∫ x, halfSum p q x * φ x ∂base N d) =
      ((∫ x, p x * φ x ∂base N d) + ∫ x, q x * φ x ∂base N d)/2 := by
  simp only [halfSum,div_mul_eq_mul_div,add_mul,integral_div,
    integral_add (hf.weighted hp) (hf.weighted hq)]

theorem halfSum_entropyTest (hp : Integrable p (base N d)) (hq : Integrable q (base N d))
    (hf : JointPeriodicTest φ) :
    entropyTest (base N d) (halfSum p q) (fun _ => 1) φ =
      (entropyTest (base N d) p (fun _ => 1) φ + entropyTest (base N d) q (fun _ => 1) φ)/2 := by
  unfold entropyTest
  rw [halfSum_test hp hq hf]
  ring

/-- The loss in the entropy of a mixture controls the square of the
full L¹ distance. The constant corresponds to unnormalized entropy. -/
theorem halfSum_entropy (hp : FiniteEntropyDensity (base N d) p)
    (hq : FiniteEntropyDensity (base N d) q) (hmp : Measurable p) (hmq : Measurable q)
    (hp' : ∀ x, 0 ≤ p x) (hq' : ∀ x, 0 ≤ q x) :
    Integrable (fun x => halfSum p q x * Real.log (halfSum p q x)) (base N d) ∧
    entropyIntegral (halfSum p q) ≤ (entropyIntegral p + entropyIntegral q)/2 -
      (∫ x, ‖(p - q) x‖ ∂base N d)^2 / 8 := by
  refine entropy_bound (fun x => div_nonneg (add_nonneg (hp' x) (hq' x)) (by norm_num))
    (halfSum_mass hp.mass hq.mass) ((hmp.add hmq).div_const 2) ?_
  intro φ hf
  rw [halfSum_entropyTest hp.integrable hq.integrable hf,entropyIntegral_eq hp.mass hp.finite,
    entropyIntegral_eq hq.mass hq.finite]
  have hv := l1_sq_le_entropyGap (φ := φ) hp hq hmp hmq ⟨hf.1.continuous.measurable,hf.2.2⟩
  unfold entropyGap at hv
  linarith only [hv]

end PeriodicFlow

end JabinWang
