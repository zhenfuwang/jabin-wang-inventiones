import JabinWang.JFA.InitialWeight

/-!
# From geometric tail errors to an exponential moment

The errors need only dominate the density on successive superlevel
sets. Integrating truncated exponentials and summing the increments
avoids dividing by a possibly vanishing density.
-/

namespace JabinWang.JFA
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {q f : Z → ℝ}
  {H B : ℝ} {e : ℕ → Z → ℝ}

theorem exp_of_geometric_errors (hq : Density m q) (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (hH : 0 < H) (hB : 0 ≤ B) (hi : ∀ n, Integrable (e n) m) (he : ∀ n z, 0 ≤ e n z)
    (hb : ∀ n, (∫ z, e n z ∂m) ≤ B * (1/4 : ℝ)^n)
    (ht : ∀ (n : ℕ) z, H * (n+1 : ℝ) < f z → q z ≤ e n z) :
    ExponentialBound (lawOfDensity m q) f (Real.log 2 / H) (2 + 8*B) := by
  let δ := Real.log 2 / H
  have hd : 0 < δ := div_pos (Real.log_pos (by norm_num)) hH
  let R := fun n : ℕ => H * (n+1 : ℝ)
  let F := fun n z => q z * Real.exp (δ * min (f z) (R n))
  have hpos (n z) : 0 ≤ F n z := mul_nonneg (hq.nonneg _) (Real.exp_pos _).le
  have hu (n z) : Real.exp (δ * min (f z) (R n)) ≤ 2 ^ (n+1) := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le)).trans_eq ?_
    unfold δ R
    rw [← mul_assoc,div_mul_cancel₀ _ hH.ne',mul_comm]
    simpa only [Nat.cast_add,Nat.cast_one,Real.exp_log (by norm_num : (0:ℝ) < 2)] using
      Real.exp_nat_mul (Real.log 2) (n+1)
  have hF (n) : Integrable (F n) m := by
    refine (hq.integrable.mul_const (2 ^ (n+1) : ℝ)).mono'
      (hq.measurable.mul (measurable_const.mul (hf.min measurable_const)).exp).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hpos n z)]
    exact mul_le_mul_of_nonneg_left (hu n z) (hq.nonneg _)
  have hstep (n z) : F (n+1) z ≤ F n z + 2 ^ (n+2) * e n z := by
    by_cases hz : R n < f z
    · exact le_add_of_nonneg_of_le (hpos _ _) ((mul_comm _ _).le.trans
        (mul_le_mul (hu (n+1) z) (ht n z hz) (hq.nonneg _) (by positivity)))
    · have hle := le_of_not_gt hz
      have hr : R n ≤ R (n+1) := by unfold R; push_cast; linarith
      unfold F
      rw [min_eq_left hle,min_eq_left (hle.trans hr)]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (he n z))
  have hsum (n) : (∫ z, F n z ∂m) ≤ 2 + 8*B*(1-(1/2 : ℝ)^n) := by
    induction n with
    | zero =>
      refine (integral_mono (hF 0) (hq.integrable.mul_const (2 ^ (0+1:ℕ)))
        (fun z => mul_le_mul_of_nonneg_left (hu 0 z) (hq.nonneg _))).trans_eq ?_
      simp [integral_mul_const,hq.mass]
    | succ n ih =>
      refine (integral_mono (hF _) ((hF n).add ((hi n).const_mul _)) (hstep n)).trans ?_
      rw [integral_add' (hF n) ((hi n).const_mul _),integral_const_mul]
      refine (add_le_add ih (mul_le_mul_of_nonneg_left (hb n) (by positivity))).trans_eq ?_
      have hp : (2:ℝ)^n * (1/4:ℝ)^n = (1/2:ℝ)^n := by rw [← mul_pow]; norm_num
      rw [pow_succ (1/2:ℝ),pow_add]
      linear_combination 4 * B * hp
  have hl (z) : Tendsto (fun n => F n z) atTop (𝓝 (q z * Real.exp (δ * f z))) := by
    obtain ⟨n,hz⟩ := exists_nat_gt (f z / H)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    have hu' : f z ≤ R k := by
      unfold R
      rw [mul_comm]
      exact (div_le_iff₀ hH).mp (hz.le.trans (le_add_of_le_of_nonneg
        (Nat.cast_le.mpr hk) zero_le_one))
    simp only [F,min_eq_left hu']
  have hm : Measurable (fun z => q z * Real.exp (δ * f z)) :=
    hq.measurable.mul (measurable_const.mul hf).exp
  obtain ⟨hi',hb'⟩ := fatou_bound (F := F) (B := 2+8*B) hF
    (fun n => ae_of_all _ (hpos n)) hm (ae_of_all _ hl) (fun n =>
      (hsum n).trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (by positivity)))))
  refine ⟨hd,hf,hn,(hq.weighted _).mpr hi',?_⟩
  rw [hq.integral]
  exact hb'

end
end JabinWang.JFA
