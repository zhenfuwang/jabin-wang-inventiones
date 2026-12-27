import JabinWang.Partition
import JabinWang.Coordinates
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The diagonal contribution and Jensen lower bound for the partition function
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {g : X → ℝ} {B : ℝ} {N p q : ℕ}

variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
  (hlp : LpGrowth μ g B)

include hK hc hg hb hlp

theorem integral_meanInteraction (hN : 0 < N) :
    (∫ x : Fin N → X, meanInteraction K x ∂Measure.pi fun _ => μ) =
      ∫ x, K x x ∂μ := by
  let m := Measure.pi fun _ : Fin N => μ
  have hi (i j : Fin N) : Integrable (fun x => K (x i) (x j)) m := by
    have he : pairProduct K (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) =
        fun x => K (x i) (x j) := by funext x; simp [pairProduct]
    rw [← he]
    exact integrable_pairProduct hK hg hb
      (hlp.integrable_pow hg) (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have he (i j : Fin N) : (∫ x, K (x i) (x j) ∂m) =
      if i = j then (∫ x, K x x ∂μ) else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      have hp := measurePreserving_eval (fun _ : Fin N => μ) i
      have hm : Measurable (fun x => K x x) := hK.comp (measurable_id.prodMk measurable_id)
      exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
        (by rw [hp.map_eq])
    · rw [if_neg h]
      have hp := measurePreserving_pair μ (Ne.symm h)
      have hu : Integrable (Function.uncurry K) (μ.prod μ) :=
        (hp.integrable_comp hK.aestronglyMeasurable).mp (hi i j)
      refine (integral_map hp.measurable.aemeasurable hK.aestronglyMeasurable).symm.trans ?_
      rw [hp.map_eq,integral_prod _ hu]
      simp [Function.uncurry,hc.2]
  unfold meanInteraction pairSum
  rw [integral_div,integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi i j)]
  have he' (i : Fin N) := integral_finset_sum univ (fun j _ => hi i j)
  simp only [he',he,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hN).ne'

theorem partitionFunction_lower (hB : 0 ≤ B) (hsmall : 4 * Real.exp 1 ^ 2 * B < 1)
    (hN : 0 < N) :
    Real.exp (∫ x, K x x ∂μ) ≤ partitionFunction μ K N := by
  have hi : Integrable (meanInteraction (N := N) K) (Measure.pi fun _ => μ) := by
    simpa only [meanInteraction,pow_one] using
      (integrable_pairSum_pow hK hg hb (hlp.integrable_pow hg) N 1).div_const (N : ℝ)
  have hs : (4 * Real.exp 1 ^ 2 * B) ^ 2 < 1 := by
    nlinarith [show 0 ≤ 4 * Real.exp 1 ^ 2 * B by positivity]
  rw [← integral_meanInteraction hK hc hg hb hlp hN,partitionFunction_eq hN hK]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hi
    (theorem4_of_envelope hK hc hg hb hlp hB hN le_rfl hs).1

end JabinWang
