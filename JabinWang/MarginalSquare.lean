import JabinWang.ProjectionMarginal

/-!
# Sharp contraction of marginal chi-squared divergences
-/

namespace JabinWang
open CoordinateProjection

open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {N k : ℕ} {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : (Fin N → X) → ℝ}

/-- An exchangeable density whose marginals of orders less than r
match the product law has squared error contraction factor
`k.choose r / N.choose r`. The scaled formulation includes r > N.
The proof applies to signed functions with any common center c. -/
theorem ExchangeableDensity.marginal_square (hex : ExchangeableDensity μ f)
    (hf : Measurable f) (hi : MemLp f 2 (law μ N)) {c : ℝ}
    (r : ℕ) (hz : ∀ j < r, ∀ b : Fin j ↪ Fin N,
      marginalDensity μ b f =ᵐ[law μ j] fun _ => c) (a : Fin k ↪ Fin N) :
    (N.choose r : ℝ) * (∫ y, (marginalDensity μ a f y - c)^2 ∂law μ k) ≤
      (k.choose r : ℝ) * ∫ x, (f x - c)^2 ∂law μ N := by
  let g := fun x => f x - c
  have hg : Measurable g := hf.sub measurable_const
  have hj : MemLp g 2 (law μ N) := hi.sub (memLp_const c)
  have hx : ExchangeableDensity μ g := fun e => (hex e).sub (ae_eq_refl (fun _ => c))
  have hu := hi.integrable (by norm_num)
  have hv (A : Finset (Fin N)) (ha : A.card < r) : energy μ g A = 0 := by
    obtain ⟨b,hb⟩ := exists_labels A
    have he := centered_energy b hf hu c
    rw [hb] at he
    refine he.trans (Eq.trans (integral_congr_ae ?_) (integral_zero _ _))
    filter_upwards [hz _ ha b] with y hy
    rw [hy, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
  have hb := binomial_bound hx hg hj r hv (labels a)
  rw [card_labels, show energy μ g (labels a) = _ from centered_energy a hf hu c] at hb
  simpa only [energy,keep_univ] using hb

/-- Exact one-site matching gives a second-order improvement over the
usual linear bound. Both sides use the unnormalized divergence. -/
theorem ExchangeableDensity.marginal_chiSquare (hex : ExchangeableDensity μ f)
    (hf : Measurable f) (hi : MemLp f 2 (law μ N))
    (hm : (∫ x, f x ∂law μ N) = 1)
    (h₁ : ∀ b : Fin 1 ↪ Fin N, marginalDensity μ b f =ᵐ[law μ 1] fun _ => 1)
    (a : Fin k ↪ Fin N) :
    (N:ℝ) * (N-1:ℝ) * (∫ y, (marginalDensity μ a f y - 1)^2 ∂law μ k) ≤
      (k:ℝ) * (k-1:ℝ) * ∫ x, (f x - 1)^2 ∂law μ N := by
  have hz : ∀ j < 2, ∀ b : Fin j ↪ Fin N, marginalDensity μ b f =ᵐ[law μ j] fun _ => 1 := by
    intro j hj
    interval_cases j
    · intro b
      refine ae_of_all _ fun x => ?_
      have he : marginalDensity μ b f = fun _ => marginalDensity μ b f x :=
        funext fun y => congrArg _ (Subsingleton.elim y x)
      have ht := marginalDensity_mass b hm
      rw [he] at ht
      simpa using ht
    exact h₁
  have h := hex.marginal_square hf hi 2 hz a
  rw [Nat.cast_choose_two,Nat.cast_choose_two] at h
  linarith only [h]

end JabinWang
