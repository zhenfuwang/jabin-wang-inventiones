import JabinWang.SobolevAverage

/-!
# The cost on the enlarged cell in the covering estimate

A ball of radius five around the origin meets at most eleven unit
cells in each coordinate. Translating the zero extension from the
fundamental cell gives a nonnegative integrable majorant.
-/

namespace JabinWang.Morrey
open MeasureTheory Set Metric

variable {d : ℕ} {F : Cell d → ℝ}

theorem enlarged_cost (hp : ∀ b : Fin d → ℤ, Function.Periodic F (fun j => (b j : ℝ)))
    (hi : Integrable F (torusVolume d)) (hn : ∀ x, 0 ≤ F x) :
    (∫ x in closedBall 0 5, F x) ≤ 11^d * ∫ x, F x ∂torusVolume d := by
  let I := Fin d → Icc (-5 : ℤ) 5
  let Q : Set (Cell d) := univ.pi fun _ => Ico 0 1
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  let v := fun a : I => fun j => ((a j).val : ℝ)
  let f := Q.indicator F
  let g := fun (a : I) (x : Cell d) => f (x - v a)
  have hf : Integrable f volume := (show IntegrableOn F Q volume from hi).integrable_indicator hQ
  have hg (a : I) (_ : a ∈ Finset.univ) : Integrable (g a) volume :=
    ((measurePreserving_sub_right volume (v a)).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hgn (a : I) (x : Cell d) : 0 ≤ g a x := indicator_nonneg (fun y _ => hn y) _
  have hu (a : I) : (∫ x, g a x) = ∫ x, F x ∂torusVolume d := by
    unfold g f
    rw [integral_sub_right_eq_self, integral_indicator hQ]
    rfl
  rw [← integral_indicator measurableSet_closedBall]
  refine (integral_mono_of_nonneg (ae_of_all _ (indicator_nonneg (fun y _ => hn y)))
    (integrable_finset_sum Finset.univ hg) ?_).trans_eq ?_
  · filter_upwards with x
    by_cases hx : x ∈ closedBall (0 : Cell d) 5
    · have hxb (j : Fin d) : ⌊x j⌋ ∈ Icc (-5 : ℤ) 5 := by
        have h : |x j| ≤ 5 := (norm_le_pi_norm x j).trans (mem_closedBall_zero_iff.mp hx)
        obtain ⟨hl,hr⟩ := abs_le.mp h
        constructor
        · exact Int.le_floor.mpr (by norm_num; exact hl)
        · exact (Int.floor_mono hr).trans (by norm_num)
      let a : I := fun j => ⟨⌊x j⌋,hxb j⟩
      have hmem : x - v a ∈ Q := fun j _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have he : g a x = F x := by
        unfold g f
        rw [indicator_of_mem hmem]
        exact (hp (fun j => ⌊x j⌋)).sub_eq x
      rw [indicator_of_mem hx]
      exact he.symm.le.trans (Finset.single_le_sum (f := fun i => g i x)
        (fun i _ => hgn i x) (Finset.mem_univ a))
    rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun i _ => hgn i x
  · rw [integral_finset_sum Finset.univ hg]
    have he : Fintype.card (Icc (-5 : ℤ) 5) = 11 := by decide
    simp [hu, I, he]

end JabinWang.Morrey
