import JabinWang.JFA.Fluctuation

/-!
# The stronger kinetic cancellation in JFA Lemma 3

A label used once as a score can occur arbitrarily many times as a
source of force, even in the same factor. Its velocity still occurs only
once. We construct the bounded spatial multiplier explicitly.
-/

namespace JabinWang.JFA

open MeasureTheory Finset Function
open scoped RealInnerProductSpace

variable {Z X V : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V]
  {μ : Measure Z} [IsProbabilityMeasure μ] {π : Z → X} {K : X → X → V} {S : Z → V}
  {M : ℝ} {n N p : ℕ} (hK : BoundedForce K M) (hs : VelocityScore μ π S)

include hK hs

private theorem singleton_slice {b : Fin (n + 1)} {I J : MultiIndex (n + 1) p}
    (hb : multiplicity I b = 1) (y : Fin n → Z) :
    ∫ t, pairProduct (fluctuation μ π K S) I J (b.insertNth (α := fun _ => Z) t y) ∂μ = 0 := by
  obtain ⟨j,hj⟩ := card_eq_one.mp hb
  have hI (i : Fin p) : I i = b ↔ i = j := by
    simpa only [mem_filter, mem_univ, true_and, mem_singleton] using
      (show i ∈ univ.filter (fun k => I k = b) ↔ i ∈ ({j} : Finset (Fin p)) by rw [hj])
  obtain ⟨z₀,_⟩ := nonempty_of_measure_ne_zero (show μ Set.univ ≠ 0 by simp)
  let fill (z : Z) := b.insertNth (α := fun _ => Z) z y
  let pos (i : Fin (n+1)) (x : X) := if i = b then x else π (fill z₀ i)
  have hpos (i) : Measurable (pos i) := by
    by_cases h : i = b
    · simpa [pos,h] using (measurable_id : Measurable (id : X → X))
    · simp [pos,h,measurable_const]
  have hfixed (i : Fin (n+1)) (hi : i ≠ b) (z : Z) : fill z i = fill z₀ i := by
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [fill]
  have hproj (i) (z) : π (fill z i) = pos i (π z) := by
    by_cases h : i = b
    · simp [h,pos,fill]
    · simp only [pos, if_neg h, hfixed i h z]
  let D (i : Fin p) (x : X) :=
    K (pos (I i) x) (pos (J i) x) - field μ π K (pos (I i) x)
  have hD (i) : Measurable (D i) :=
    (hK.measurable.comp ((hpos (I i)).prodMk (hpos (J i)))).sub
      ((hK.field_measurable hs.position).comp (hpos _))
  have hDb (i x) : ‖D i x‖ ≤ 2 * M := hK.sub_field_le π _ _
  let C (i : Fin p) (x : X) := ⟪S (fill z₀ (I i)), D i x⟫
  let G (x : X) := (∏ i ∈ univ.erase j, C i x) • D j x
  have hG : Measurable G := by
    refine (Finset.measurable_prod (f := C) (univ.erase j) ?_).smul (hD _)
    intro i _
    exact continuous_inner.measurable.comp (measurable_const.prodMk (hD i))
  have hbG : ∃ L : ℝ, ∀ x, ‖G x‖ ≤ L := by
    refine ⟨(∏ i ∈ univ.erase j, ‖S (fill z₀ (I i))‖ * (2*M)) * (2*M), fun x => ?_⟩
    rw [show G x = (∏ i ∈ univ.erase j, C i x) • D j x from rfl, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    refine mul_le_mul (prod_le_prod (fun _ _ => abs_nonneg _) ?_) (hDb j x)
      (norm_nonneg _) (prod_nonneg (fun _ _ => mul_nonneg (norm_nonneg _)
        (mul_nonneg (by norm_num) hK.nonneg)))
    exact fun i _ => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hDb i x) (norm_nonneg _))
  have he (z : Z) : pairProduct (fluctuation μ π K S) I J (fill z) = ⟪S z, G (π z)⟫ := by
    unfold pairProduct fluctuation
    simp only [hproj]
    change (∏ i, ⟪S (fill z (I i)), D i (π z)⟫) = _
    rw [← mul_prod_erase _ _ (mem_univ j), (hI j).mpr rfl,
      show fill z b = z from Fin.insertNth_apply_same _ _ _, mul_comm]
    unfold G
    rw [real_inner_smul_right]
    congr 1
    exact prod_congr rfl fun i hi => by
      rw [hfixed (I i) (mt (hI i).mp (mem_erase.mp hi).1) z]
  exact (integral_congr_ae (ae_of_all μ he)).trans (hs.orthogonal G hG hbG)

/-- A singleton on the left suffices, without any restriction on the right word. -/
theorem singleton_score {I J : MultiIndex N p} {b : Fin N}
    (hi : Integrable (pairProduct (fluctuation μ π K S) I J) (iid μ N))
    (hb : multiplicity I b = 1) :
    (∫ z, pairProduct (fluctuation μ π K S) I J z ∂iid μ N) = 0 := by
  cases N with
  | zero => exact Fin.elim0 b
  | succ n =>
      have h := (measurePreserving_piFinSuccAbove (fun _ => μ) b).symm
      rw [← h.integral_comp']
      refine (integral_prod_symm _ ((h.integrable_comp_emb
        (MeasurableEquiv.measurableEmbedding _)).mpr hi)).trans ?_
      exact (integral_congr_ae (ae_of_all _ (singleton_slice hK hs (J := J) hb))).trans
        (integral_zero _ _)

/-- Lemma 3. The integrability hypothesis rules out any use of the
default value of an undefined integral in the cancellation statement. -/
theorem lemma3 [CompleteSpace V] {I J : MultiIndex N p}
    (hi : Integrable (pairProduct (fluctuation μ π K S) I J) (iid μ N))
    (hbad : (∃ b, multiplicity I b = 1) ∨ (∃ b, multiplicity I b = 0 ∧ multiplicity J b = 1)) :
    (∫ z, pairProduct (fluctuation μ π K S) I J z ∂iid μ N) = 0 := by
  rcases hbad with ⟨b,hb⟩|⟨b,h₁,h₂⟩
  · exact singleton_score hK hs hi hb
  · exact integral_pairProduct_zero (fluctuation_centered hK hs) hi
      (fun h => h b (by omega))

end JabinWang.JFA
