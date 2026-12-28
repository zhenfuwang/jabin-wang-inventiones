import JabinWang.SkewInterfaceConcentration

/-!
# Divergence of superlinear velocity moments
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

namespace Skew

namespace Potential

variable {d m : ℕ} {a : ℝ}

open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {i j : Fin (m+1)} {r : ℝ} {e : Fin (m+1) → E}
    {G : ℕ → Cell (m+1) → E} {g : Cell (m+1) → ℝ}

private theorem excess_power {x y K : ℝ} (h : |x| ≤ y) (hK : 0 < K) (hr : 1 < r) :
    max (|x| - K) 0 * K ^ (r - 1) ≤ y ^ r := by
  have hy := (abs_nonneg x).trans h
  by_cases hx : |x| ≤ K
  · rw [max_eq_right (sub_nonpos.mpr hx),zero_mul]
    exact Real.rpow_nonneg hy _
  have hp := (lt_of_not_ge hx).trans_le h
  rw [max_eq_left (sub_nonneg.mpr (lt_of_not_ge hx).le)]
  calc
    _ ≤ y * y ^ (r - 1) := mul_le_mul ((sub_le_self _ hK.le).trans h)
      (rpow_le_rpow hK.le hp.le (sub_nonneg.mpr hr.le)) (Real.rpow_nonneg hK.le _) hy
    _ = _ := by
      rw [mul_comm,← Real.rpow_add_one (hK.trans hp).ne',sub_add_cancel]

/-- No sequence of ordinary bounded velocities with this distributional
limit can have a bounded moment of any fixed order above one. -/
theorem band_moments (hij : i ≠ j) (ha : a ∈ Ioo (0:ℝ) 1)
    (he : Orthonormal ℝ e) (hg : Integrable g (torusVolume (m+1)))
    (hb : ∀ n, MemLp (G n) ⊤ (torusVolume (m+1)))
    (ht : ∀ φ, PeriodicTest φ → Tendsto (fun n => ∫ x, ⟪G n x,e i⟫ * φ x ∂torusVolume (m+1))
      atTop (𝓝 ((∫ x, g x * φ x ∂torusVolume (m+1)) + potentialKernel (band i j a).coeff i φ)))
    (hr : 1 < r) :
    Tendsto (fun n => ∫ x, ‖G n x‖ ^ r ∂torusVolume (m+1)) atTop atTop := by
  have hi (n) : Integrable (fun x => ⟪G n x,e i⟫) (torusVolume (m+1)) :=
    ((hb n).integrable le_top).inner_const (e i)
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨K,hK,hC⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hr)).eventually (eventually_ge_atTop C))).exists
  filter_upwards [band_concentration hij ha hg hi ht K one_lt_two] with n hn
  have hp := zero_lt_one.trans hr
  have hI : Integrable (fun x => ‖G n x‖ ^ r) (torusVolume (m+1)) := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      ((hb n).mono_exponent (show ENNReal.ofReal r ≤ ⊤ from le_top)).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  refine hC.trans ((le_mul_of_one_le_left (Real.rpow_nonneg hK.le _) hn.le).trans ?_)
  rw [← integral_mul_const]
  refine integral_mono ((((hi n).abs.sub (integrable_const K)).pos_part).mul_const _)
    hI fun x => excess_power ?_ hK hr
  simpa only [he.norm_eq_one,mul_one] using abs_real_inner_le_norm (G n x) (e i)

end Potential

end Skew

end

end JabinWang
