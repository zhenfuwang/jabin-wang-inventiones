import JabinWang.PairIndex

/-!
# Cancellation in the double sum

Lemma 10 of Jabin and Wang, Section 5.2.2. A label occurring exactly once
across the two words enters only one factor. Integrating in that coordinate
first gives zero by centering in the corresponding argument.
-/

namespace JabinWang

open Finset MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : X → X → ℝ}
variable {n N p : ℕ}

/-- On each slice, isolate the unique occurrence of `b` in the second argument. -/
private theorem integral_pair_slice_zero (hc : ∀ z, ∫ x, φ z x ∂μ = 0)
    {b : Fin (n + 1)} {I J : MultiIndex (n + 1) p}
    (hzero : multiplicity I b = 0) (hone : multiplicity J b = 1) (y : Fin n → X) :
    ∫ t, pairProduct φ I J (b.insertNth (α := fun _ => X) t y) ∂μ = 0 := by
  have hI (i : Fin p) : I i ≠ b := card_filter_eq_zero_iff.mp hzero i (mem_univ i)
  obtain ⟨j, hj⟩ := card_eq_one.mp hone
  have hJ (i : Fin p) : J i = b ↔ i = j := by
    simpa only [mem_filter, mem_univ, true_and, mem_singleton] using
      (show i ∈ univ.filter (fun k => J k = b) ↔ i ∈ ({j} : Finset (Fin p)) by rw [hj])
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (hI j)
  let fill := fun t => b.insertNth (α := fun _ => X) t y
  have fixed (i : Fin (n + 1)) (hi : i ≠ b) (t : X) : fill t i = fill (y r) i := by
    obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hi
    simp only [fill, Fin.insertNth_apply_succAbove]
  let C := ∏ i ∈ univ.erase j, φ (fill (y r) (I i)) (fill (y r) (J i))
  have hprod (t : X) : pairProduct φ I J (fill t) = φ (y r) t * C := by
    have hleft : fill t (I j) = y r := by
      rw [← hr]
      exact Fin.insertNth_apply_succAbove _ _ _ _
    unfold pairProduct
    rw [← mul_prod_erase _ _ (mem_univ j), hleft, (hJ j).mpr rfl,
      show fill t b = t from Fin.insertNth_apply_same _ _ _]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have hne : J i ≠ b := mt (hJ i).mp (mem_erase.mp hi).1
    rw [fixed _ (hI i) t, fixed _ hne t]
  change ∫ t, pairProduct φ I J (fill t) ∂μ = 0
  simp_rw [hprod]
  rw [integral_mul_const, hc, zero_mul]

/-- Lemma 10 for any word length, without first relabeling the particles. -/
theorem integral_pairProduct_zero [IsProbabilityMeasure μ] {I J : MultiIndex N p}
    (hc : DoubleCentered μ φ)
    (hint : Integrable (pairProduct φ I J) (Measure.pi fun _ => μ)) (hbad : ¬ Compatible I J) :
    (∫ x, pairProduct φ I J x ∂(Measure.pi fun _ => μ)) = 0 := by
  unfold Compatible at hbad
  push_neg at hbad
  obtain ⟨b, hb⟩ := hbad
  cases N with
  | zero => exact Fin.elim0 b
  | succ n =>
    have h := (measurePreserving_piFinSuccAbove (fun _ => μ) b).symm
    rw [← h.integral_comp']
    refine (integral_prod_symm _ ((h.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).mpr hint)).trans ?_
    have hz (y : Fin n → X) :
        ∫ t, pairProduct φ I J (b.insertNth (α := fun _ => X) t y) ∂μ = 0 := by
      rcases Nat.add_eq_one_iff.mp hb with ⟨hI, hJ⟩ | ⟨hI, hJ⟩
      · exact integral_pair_slice_zero hc.2 hI hJ y
      · exact integral_pair_slice_zero (φ := fun x z => φ z x) hc.1 hJ hI y
    exact (integral_congr_ae (Filter.Eventually.of_forall hz)).trans (integral_zero _ _)

end JabinWang
