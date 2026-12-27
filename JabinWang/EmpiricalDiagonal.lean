import JabinWang.Partition
import JabinWang.Coordinates

/-!
# Choosing a diagonal representative for the partition function
-/

namespace JabinWang
open MeasureTheory Finset Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ}
  {K L : X → X → ℝ} {a : ℝ}

/-- The off-diagonal labels see the product law. The data on coincident
labels must be compared separately under the one-particle law. -/
theorem meanInteraction_diagonal_shift (hN : 0 < N)
    (he : Function.uncurry K =ᵐ[μ.prod μ] Function.uncurry L)
    (hd : ∀ᵐ x ∂μ, K x x = L x x + a) :
    ∀ᵐ x : Fin N → X ∂Measure.pi (fun _ => μ),
      meanInteraction K x = meanInteraction L x + a := by
  have h (i j : Fin N) :
      ∀ᵐ x : Fin N → X ∂Measure.pi (fun _ => μ),
        K (x i) (x j) = L (x i) (x j) + if i = j then a else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [if_true]
      exact (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae hd
    · simp only [if_neg hij,add_zero]
      exact (measurePreserving_pair μ (Ne.symm hij)).quasiMeasurePreserving.ae he
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
  simp only [meanInteraction,pairSum,hx,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn := (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne'
  rw [add_div,mul_div_cancel_left₀ _ hn]

theorem partitionFunction_diagonal_shift (hN : 0 < N)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (he : Function.uncurry K =ᵐ[μ.prod μ] Function.uncurry L)
    (hd : ∀ᵐ x ∂μ, K x x = L x x + a) :
    partitionFunction μ K N = partitionFunction μ L N * exp a := by
  rw [partitionFunction_eq hN hK,partitionFunction_eq hN hL,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [meanInteraction_diagonal_shift hN he hd] with x hx
  rw [hx,exp_add]

end JabinWang
