import JabinWang.DoubleCancellation
import JabinWang.PairEnvelope
import JabinWang.WeightedPairs

/-!
# Expansion and reduction of the moments of the double sum

The two projections of a word on ordered pairs give the words `I` and `J`
in (60). Integrating each term and using Lemma 10 restricts the sum to
`compatiblePairs`, with possible further cancellations.
-/

namespace JabinWang
open Finset MeasureTheory

variable {X : Type*} {N : ℕ} {φ : X → X → ℝ} {g : X → ℝ}

/-- The unnormalized sum over ordered pairs, including self-interactions. -/
noncomputable def pairSum (φ : X → X → ℝ) (x : Fin N → X) : ℝ :=
  ∑ i, ∑ j, φ (x i) (x j)

/-- Algebraic expansion, valid for odd and even powers. -/
theorem pairSum_pow (φ : X → X → ℝ) (p : ℕ) (x : Fin N → X) :
    pairSum φ x ^ p =
      ∑ w : MultiIndex N p × MultiIndex N p, pairProduct φ w.1 w.2 x := by
  let F (a : Fin N × Fin N) := φ (x a.1) (x a.2)
  have h : pairSum φ x = ∑ a, F a := (Fintype.sum_prod_type F).symm
  rw [h, Finset.sum_pow', Fintype.piFinset_univ]
  exact Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin p) (fun _ => Fin N) (fun _ => Fin N)) _ _ fun _ => rfl

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem measurable_pairSum (hφ : Measurable (Function.uncurry φ)) :
    Measurable (pairSum (N := N) φ) := by
  have he (i : Fin N) : Measurable (fun x : Fin N → X => x i) := measurable_pi_apply i
  exact Finset.measurable_sum univ fun i _ =>
    Finset.measurable_sum univ fun j _ => hφ.comp ((he i).prodMk (he j))

variable (hφ : Measurable (Function.uncurry φ)) (hg : ∀ x, 0 ≤ g x)
  (hb : ∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x) (hi : ∀ n : ℕ, Integrable (fun x => g x ^ n) μ)

include hφ hg hb hi

theorem integrable_pairSum_pow (N p : ℕ) :
    Integrable (fun x : Fin N → X => pairSum φ x ^ p) (Measure.pi fun _ => μ) := by
  simp_rw [pairSum_pow]
  exact integrable_finset_sum univ fun w _ => integrable_pairProduct hφ hg hb hi w.1 w.2

/-- Equation (60) with all terms prohibited by Lemma 10 removed. -/
theorem integral_pairSum_pow_eq (hc : DoubleCentered μ φ) (N p : ℕ) :
    (∫ x : Fin N → X, pairSum φ x ^ p ∂(Measure.pi fun _ => μ)) =
      ∑ w ∈ compatiblePairs N p,
        ∫ x, pairProduct φ w.1 w.2 x ∂(Measure.pi fun _ => μ) := by
  simp_rw [pairSum_pow]
  rw [integral_finset_sum _ (fun w _ => integrable_pairProduct hφ hg hb hi w.1 w.2)]
  symm
  apply sum_subset (subset_univ _)
  rintro ⟨I, J⟩ _ hbad
  exact integral_pairProduct_zero hc (integrable_pairProduct hφ hg hb hi I J)
    (mt mem_compatiblePairs.mpr hbad)

/-- The analytic cost of each surviving term times the total factorial weight. -/
theorem integral_pairSum_pow_le (hc : DoubleCentered μ φ) {D : ℝ}
    (hm : ∀ n : ℕ, (∫ x, g x ^ n ∂μ) ≤ D ^ n * n.factorial) (N p : ℕ) :
    (∫ x : Fin N → X, pairSum φ x ^ p ∂(Measure.pi fun _ => μ)) ≤
      D ^ p * (pairWeight N p : ℝ) := by
  rw [integral_pairSum_pow_eq hφ hg hb hi hc, pairWeight, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun w _ => (le_abs_self _).trans ?_
  exact abs_integral_pairProduct_le hφ hg hb hi hm w.1 w.2

end JabinWang
