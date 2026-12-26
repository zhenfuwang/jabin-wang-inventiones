import JabinWang.Distinguished
import JabinWang.Expansion

/-!
# Singleton cancellation

The distinguished particle `a` enters the first argument of every kernel.
For any other particle `b` appearing only once, integrate out coordinate
`b` first. Centering in the second variable then kills the entire term.
-/

namespace JabinWang
open Finset MeasureTheory

variable {X : Type*} [MeasurableSpace X] {n N p : ℕ} {ψ : X → X → ℝ}
variable {μ : Measure X}

/-- Integrate on the slice with all coordinates except `b` fixed to `y`. -/
private theorem integral_slice_zero
    (hc : ∀ z, ∫ x, ψ z x ∂μ = 0)
    {a b : Fin (n + 1)} {I : MultiIndex (n + 1) p}
    (hne : b ≠ a) (hone : multiplicity I b = 1) (y : Fin n → X) :
    ∫ t, wordProduct ψ a I (b.insertNth (α := fun _ => X) t y) ∂μ = 0 := by
  obtain ⟨j, hj⟩ := card_eq_one.mp hone
  have hjb : I j = b := by
    have h : j ∈ univ.filter fun i => I i = b := by rw [hj]; exact mem_singleton_self _
    exact (mem_filter.mp h).2
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne.symm
  let fill := fun t => b.insertNth (α := fun _ => X) t y
  let C := ∏ i ∈ univ.erase j, ψ (y r) (fill (y r) (I i))
  have hprod (t : X) : wordProduct ψ a I (fill t) = ψ (y r) t * C := by
    have ha : fill t a = y r := by rw [← hr]; exact Fin.insertNth_apply_succAbove _ _ _ _
    unfold wordProduct
    rw [← mul_prod_erase _ _ (mem_univ j), ha, hjb, show fill t b = t from
      Fin.insertNth_apply_same _ _ _]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hi' : I i ≠ b := by
      intro he
      have hm : i ∈ univ.filter fun k => I k = b := mem_filter.mpr ⟨mem_univ _, he⟩
      rw [hj, mem_singleton] at hm
      exact (mem_erase.mp hi).1 hm
    obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hi'
    simp only [← hs, fill, Fin.insertNth_apply_succAbove]
  change ∫ t, wordProduct ψ a I (fill t) ∂μ = 0
  simp_rw [hprod]
  rw [integral_mul_const, hc, zero_mul]

/-- The cancellation used after (52), valid for every word length. -/
theorem integral_wordProduct_zero [SigmaFinite μ]
    (hc : ∀ z, ∫ x, ψ z x ∂μ = 0)
    {a b : Fin N} {I : MultiIndex N p}
    (hint : Integrable (wordProduct ψ a I) (Measure.pi fun _ => μ))
    (hne : b ≠ a) (hone : multiplicity I b = 1) :
    ∫ x, wordProduct ψ a I x ∂(Measure.pi fun _ => μ) = 0 := by
  cases N with
  | zero => exact Fin.elim0 a
  | succ n =>
    have h := (measurePreserving_piFinSuccAbove (fun _ => μ) b).symm
    rw [← h.integral_comp']
    refine (integral_prod_symm _ ((h.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).mpr hint)).trans ?_
    have hz (y : Fin n → X) := integral_slice_zero hc hne hone y
    exact (integral_congr_ae (Filter.Eventually.of_forall hz)).trans (integral_zero _ _)

/-- After cancellation, only the admissible words enter the moment bound. -/
theorem integral_sum_pow_le [IsProbabilityMeasure μ] {B : ℝ}
    (hψ : Measurable (Function.uncurry ψ)) (hB : 0 ≤ B) (hb : ∀ x y, |ψ x y| ≤ B)
    (hc : ∀ z, ∫ x, ψ z x ∂μ = 0) (a : Fin N) (p : ℕ) :
    (∫ x : Fin N → X, (∑ i, ψ (x a) (x i)) ^ p ∂(Measure.pi fun _ => μ)) ≤
      ((admissible a p).card : ℝ) * B ^ p := by
  let F (I : MultiIndex N p) := ∫ x, wordProduct ψ a I x ∂(Measure.pi fun _ => μ)
  rw [integral_sum_pow_eq μ hψ hB hb a p]
  calc
    ∑ I, F I = ∑ I ∈ admissible a p, F I := by
      symm
      apply sum_subset (subset_univ _)
      intro I _ hn
      rw [mem_admissible] at hn
      push_neg at hn
      obtain ⟨b, hne, hone⟩ := hn
      exact integral_wordProduct_zero hc (integrable_wordProduct μ hψ hB hb a I) hne hone
    _ ≤ ∑ _I ∈ admissible a p, B ^ p := by
      exact sum_le_sum fun I _ =>
        (le_abs_self (F I)).trans (abs_integral_wordProduct_le μ hB hb a I)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end JabinWang
