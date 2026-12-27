import JabinWang.EmpiricalDiagonal
import JabinWang.Proposition3

/-!
# Diagonal values and repeated observations in Section 2.2
-/

namespace JabinWang
open MeasureTheory Finset Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
  {φ : X → ℝ} {K : X → X → ℝ}

namespace Checks.Empirical

noncomputable def diagonal (a x y : ℝ) : ℝ := if x = y then a else 0

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] [NoAtoms ν] {a : ℝ}

theorem diagonal_measurable (a : ℝ) : Measurable (Function.uncurry (diagonal a)) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    measurable_const measurable_const

theorem diagonal_centered (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν] (a : ℝ) :
    DoubleCentered ν (diagonal a) := by
  have he (x : ℝ) : ∀ᵐ y ∂ν, y ≠ x := by simp [ae_iff]
  constructor
  · intro x
    exact (integral_congr_ae ((he x).mono fun y hy =>
      show diagonal a y x = 0 from if_neg hy)).trans (integral_zero _ _)
  · intro x
    exact (integral_congr_ae ((he x).mono fun y hy =>
      show diagonal a x y = 0 from if_neg (Ne.symm hy))).trans (integral_zero _ _)

/-- An interaction that vanishes under the product law can still change
every partition function, even for arbitrarily small positive a. -/
theorem diagonal_partition (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (a : ℝ) (hN : 0 < N) :
    Function.uncurry (diagonal a) =ᵐ[ν.prod ν] (fun _ => 0) ∧
    partitionFunction ν (diagonal a) N = exp a := by
  have he : Function.uncurry (diagonal a) =ᵐ[ν.prod ν] (fun _ => 0) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (diagonal_measurable a)
      measurable_const)).mpr ?_
    filter_upwards with x
    have h : ∀ᵐ y ∂ν, y ≠ x := by simp [ae_iff]
    exact h.mono fun y hy => if_neg (Ne.symm hy)
  have hm : Measurable (Function.uncurry (fun _ _ : ℝ => (0 : ℝ))) := measurable_const
  refine ⟨he,?_⟩
  rw [partitionFunction_diagonal_shift (a := a) hN (diagonal_measurable a) hm he
    (ae_of_all _ fun x => by simp [diagonal]),partitionFunction_eq hN hm]
  simp [meanInteraction,pairSum]

theorem all_coincident (x : X) (hN : 0 < N) (hφ : Measurable φ) :
    (∫ y, φ y ∂empiricalLaw (fun _ : Fin N => x)) = φ x := by
  rw [integral_empirical _ hφ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hN).ne']

end Checks.Empirical

end JabinWang
