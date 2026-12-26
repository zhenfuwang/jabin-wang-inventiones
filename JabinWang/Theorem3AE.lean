import JabinWang.Coordinates
import JabinWang.Representative
import JabinWang.Theorem3

/-!
# Theorem 3 with almost-everywhere hypotheses

Each summand samples the kernel under one of two laws. For distinct
particles it is the product law. For self-interaction it is the image
of the single-particle law under the diagonal map.
-/

namespace JabinWang
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {ψ φ : X → X → ℝ} {B : ℝ}

/-- Agreement under the product and diagonal laws suffices for the full sum. -/
theorem interactionEnergy_congr_ae
    (hp : ∀ᵐ u ∂μ.prod μ, ψ u.1 u.2 = φ u.1 u.2) (hd : ∀ᵐ z ∂μ, ψ z z = φ z z)
    (a : Fin N) :
    interactionEnergy ψ a =ᵐ[Measure.pi fun _ => μ] interactionEnergy φ a := by
  have h : ∀ᵐ x : Fin N → X ∂(Measure.pi fun _ => μ), ∀ b, ψ (x a) (x b) = φ (x a) (x b) := by
    apply ae_all_iff.mpr
    intro b
    by_cases he : b = a
    · subst b
      exact (measurePreserving_eval (fun _ : Fin N => μ) a).quasiMeasurePreserving.ae hd
    · exact (measurePreserving_pair μ he).quasiMeasurePreserving.ae hp
  filter_upwards [h] with x hx
  simp only [interactionEnergy, hx]

/-- Equation (22) with explicit almost-everywhere bounds for both laws.
The bound is uniform over positive particle numbers and the choice of `a`. -/
theorem theorem3_ae (hψ : Measurable (Function.uncurry ψ)) (hB : 0 ≤ B)
    (hb : ∀ᵐ u ∂μ.prod μ, |ψ u.1 u.2| ≤ B) (hd : ∀ᵐ x ∂μ, |ψ x x| ≤ B)
    (hc : ∀ᵐ z ∂μ, ∫ y, ψ z y ∂μ = 0)
    (hsmall : B < 1 / (2 * Real.exp 1)) (a : Fin N) :
    (∫ x : Fin N → X, Real.exp ((1 / (N : ℝ)) *
      ∑ i, ∑ j, ψ (x a) (x i) * ψ (x a) (x j)) ∂(Measure.pi fun _ => μ)) ≤ 4 / 3 := by
  obtain ⟨φ, hφ, hbound, hcent, hprod, hdiag⟩ :=
    exists_bounded_centered_version hψ hB hb hd hc
  refine le_trans (le_of_eq ?_) (theorem3_pointwise hφ hB hbound hcent hsmall a)
  simp_rw [← interactionEnergy_eq_double_sum]
  apply integral_congr_ae
  filter_upwards [interactionEnergy_congr_ae hprod hdiag a] with x hx
  exact congrArg Real.exp hx

/-- The constant on the right of equation (22), as a function of the kernel bound. -/
noncomputable def theorem3Constant (B : ℝ) : ℝ :=
  let α := (Real.exp 1 * B) ^ 4
  let β := (Real.sqrt (2 * Real.exp 1) * B) ^ 4
  2 * (1 + 10 * α / (1 - α) ^ 3 + β / (1 - β))

/-- Theorem 3 with the published constant and explicit control of self-interaction. -/
theorem theorem3_eq22 (hψ : Measurable (Function.uncurry ψ)) (hB : 0 ≤ B)
    (hb : ∀ᵐ u ∂μ.prod μ, |ψ u.1 u.2| ≤ B) (hd : ∀ᵐ x ∂μ, |ψ x x| ≤ B)
    (hc : ∀ᵐ z ∂μ, ∫ y, ψ z y ∂μ = 0)
    (hsmall : B < 1 / (2 * Real.exp 1)) (a : Fin N) :
    (∫ x : Fin N → X, Real.exp ((1 / (N : ℝ)) *
      ∑ i, ∑ j, ψ (x a) (x i) * ψ (x a) (x j)) ∂(Measure.pi fun _ => μ)) ≤
      theorem3Constant B := by
  refine (theorem3_ae hψ hB hb hd hc hsmall a).trans ?_
  have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
  have heB := (lt_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)).mp hsmall
  have hs : Real.sqrt (2 * Real.exp 1) ≤ 2 * Real.exp 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have ha : 0 < 1 - (Real.exp 1 * B) ^ 4 :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) (by linarith) (by decide))
  have hb' : 0 < 1 - (Real.sqrt (2 * Real.exp 1) * B) ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_right hs hB
    exact sub_pos.mpr (pow_lt_one₀ (by positivity) (by linarith) (by decide))
  unfold theorem3Constant
  dsimp only
  calc
    (4 : ℝ) / 3 ≤ 2 * (1 + 0 + 0) := by norm_num
    _ ≤ _ := by gcongr <;> positivity

end JabinWang
