import JabinWang.WeightedChaos

/-!
# Marginal order dependence of the three Sobolev estimates
-/

namespace JabinWang
open Real Filter
open scoped ENNReal Topology

variable {t σ θ L D H : ℝ} {k : ℕ}

/-- The same prefactor works for one derivative, the Hilbert norm of the
gradient and the sum of all derivative norms. The powers of k differ. -/
noncomputable def gradientFactor (t D L : ℝ) :=
  t * √2 + (√t * √D + t * √2 * L)

theorem gradient_scaling (ht : 0 ≤ t) (hD : 0 ≤ D) (hH : 0 ≤ H) (hk : 0 < k) :
    let B := √(2 * k * H)
    let C := gradientFactor t D L
    let E := √t * √(D * H) + t * B * L
    E ≤ C * √((k : ℝ)^1 * H) ∧
    t * B + (√t * √(k * (D * H)) + t * B * (√k * L)) ≤ C * √((k : ℝ)^2 * H) ∧
    t * B + k * E ≤ C * √((k : ℝ)^3 * H) := by
  intro B C E
  let x := √((k : ℝ) * H)
  let a := √t * √D + t * √2 * L
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr := Real.one_le_sqrt.mpr h1
  have hb : B = √2 * x := by
    unfold B x
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have he : E ≤ a * x := by
    unfold E a
    rw [hb, Real.sqrt_mul hD]
    have hu : √H ≤ x := Real.sqrt_le_sqrt (le_mul_of_one_le_left hH h1)
    exact (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) le_rfl).trans_eq
        (by ring)
  have he' : √t * √(k * (D * H)) + t * B * (√k * L) ≤ a * (√k * x) := by
    rw [show (k : ℝ) * (D * H) = D * (k * H) by ring, Real.sqrt_mul hD, hb]
    change √t * (√D * x) + _ ≤ _
    refine (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx hr)
        (Real.sqrt_nonneg D)) (Real.sqrt_nonneg t)) le_rfl).trans_eq ?_
    unfold a
    ring
  have h2 : √((k : ℝ)^2 * H) = √k * x := by
    rw [sq, mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h3 : √((k : ℝ)^3 * H) = k * x := by
    rw [pow_succ, mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  change E ≤ (t * √2 + a) * _ ∧ _ ≤ (t * √2 + a) * _ ∧ _ ≤ (t * √2 + a) * _
  rw [pow_one, h2, h3, hb]
  rw [hb, ← mul_assoc t] at he'
  refine ⟨he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hx),
    ?_, ?_⟩
  · rw [add_mul, ← mul_assoc t]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx hr)
      (by positivity)) he'
  · rw [add_mul, ← mul_assoc t, mul_left_comm a]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx h1)
      (by positivity)) (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

end JabinWang
