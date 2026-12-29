import JabinWang.JFA.CubeMean

/-!
# Entropy loss controls all signed first moments

For arbitrary nonnegative weights on a cube, the Jensen gap for x log x
bounds half the squared norm of the signed barycenter divided by the mass.
The proof includes zero masses and does not require a lower bound.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {A J : Type*} [Fintype A] [Nonempty A]

theorem zero_of_avg_zero {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hz : (𝔼 a, p a) = 0) : p = 0 := by
  funext a
  exact (Finset.expect_eq_zero_iff_of_nonneg Finset.univ_nonempty
    (fun b _ => hp b)).mp hz a (Finset.mem_univ _)

/-- An upper bound on the entropy gap, for integrability on an infinite volume. -/
theorem gap_upper {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) :
    (𝔼 a, p a * Real.log (p a)) ≤
      (𝔼 a, p a) * Real.log (𝔼 a, p a) + (𝔼 a, p a) * Real.log (Fintype.card A) := by
  rcases (Finset.expect_nonneg (s := Finset.univ) (fun a _ => hp a)).eq_or_lt with he|hm
  · rw [zero_of_avg_zero hp he.symm]
    simp
  rw [← mul_add, Finset.expect_mul]
  apply Finset.expect_le_expect
  intro a _
  rcases (hp a).eq_or_lt with ha|ha
  · simp [← ha]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [add_comm, ← Real.log_mul (by positivity) hm.ne', Fintype.card_mul_expect]
  exact Real.log_le_log ha (Finset.single_le_sum (fun b _ => hp b) (Finset.mem_univ _))

variable [Fintype J] [DecidableEq J]

def signedMean (p : (J → Bool) → ℝ) (j : J) : ℝ := 𝔼 ω, p ω * coin ω j

theorem abs_signedMean_le {p : (J → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (j : J) :
    |signedMean p j| ≤ 𝔼 ω, p ω := by
  apply (abs_avg _).trans
  simp [abs_mul, abs_of_nonneg (hp _)]

private theorem dual_gap {p : (J → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hm : 0 < 𝔼 ω, p ω) (a : J → ℝ) :
    (𝔼 ω, p ω) * Real.log (𝔼 ω, p ω) +
      (∑ j, (signedMean p j * a j - (𝔼 ω, p ω) * (a j ^ 2 / 2))) ≤
      𝔼 ω, p ω * Real.log (p ω) := by
  let m := 𝔼 ω, p ω
  let c := ∑ j, a j ^ 2 / 2
  let u := fun (ω : J → Bool) => ∑ j, coin ω j * a j
  have hz := div_pos (Real.exp_pos c) hm
  have h := Finset.expect_le_expect (s := Finset.univ) fun ω _ =>
    mul_le_entropy_exp (hp ω) (u ω) hz
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.expect_mul,
    ← Finset.expect_div, Real.log_div (Real.exp_pos _).ne' hm.ne', Real.log_exp] at h
  have hmg : (𝔼 ω, Real.exp (u ω)) / (Real.exp c / m) ≤ m := by
    rw [div_le_iff₀ hz, mul_div_cancel₀ _ hm.ne']
    exact cube_mgf_le a
  have hu : (𝔼 ω, p ω * u ω) = ∑ j, signedMean p j * a j := by
    simp only [u, signedMean, Finset.mul_sum, ← mul_assoc, Finset.expect_sum_comm,
      Finset.expect_mul]
  rw [hu] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change m * Real.log m + ((∑ j, signedMean p j * a j) - m * c) ≤ _
  change _ ≤ _ + m * (c - Real.log m - 1) + _ at h
  linarith only [h, hmg]

theorem cube_dissipation {p : (J → Bool) → ℝ} (hp : ∀ ω, 0 ≤ p ω) :
    (𝔼 ω, p ω) * Real.log (𝔼 ω, p ω) +
      (∑ j, (signedMean p j)^2 / (𝔼 ω, p ω)) / 2 ≤ 𝔼 ω, p ω * Real.log (p ω) := by
  rcases (Finset.expect_nonneg (s := Finset.univ) (fun a _ => hp a)).eq_or_lt with he|hm
  · rw [zero_of_avg_zero hp he.symm]
    simp
  refine le_trans (le_of_eq ?_) (dual_gap hp hm (fun j => signedMean p j / (𝔼 ω, p ω)))
  rw [Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  field_simp
  ring

end
end JabinWang.JFA.Split
