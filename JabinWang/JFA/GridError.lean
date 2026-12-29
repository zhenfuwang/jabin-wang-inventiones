import JabinWang.JFA.GridTime

/-!
# Summation of local errors on arbitrary time prefixes

We use the piecewise constant secant slope, whose integral up to a
grid node telescopes exactly. The remaining fractional slab costs at
most one time step times the uniform bound on the rate.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {h t s C D : ℝ} {f : ℕ → ℝ} {g : ℝ → ℝ}

theorem node_error (hh : 0 < h) (ht : 0 ≤ t) : |node h (cell h t) - t| ≤ h := by
  have hs := in_cell hh ht
  rw [node_succ] at hs
  rw [abs_of_nonpos (sub_nonpos.mpr hs.1)]
  linarith [hs.2]

def slope (h : ℝ) (f : ℕ → ℝ) (n : ℕ) := (f (n+1) - f n) / h

theorem slope_integral (hh : 0 < h) (f : ℕ → ℝ) (n : ℕ) :
    (∫ u in 0..node h n, interpolate h (slope h f) u) = f n - f 0 := by
  rw [grid_integral hh]
  simp only [slope,← Finset.sum_div,Finset.sum_range_sub,mul_div_cancel₀ _ hh.ne']

theorem prefix_error (hh : 0 < h) (ht : 0 ≤ t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hi : IntegrableOn g (Icc 0 t)) (hb : ∀ s, |g s| ≤ D)
    (he : ∀ s, 0 ≤ s → |f (cell h s + 1) - f (cell h s) - h * g s| ≤ C * h * Real.sqrt h) :
    |f (cell h t) - f 0 - ∫ s in Icc 0 t, g s| ≤ C * Real.sqrt h * t + D * h := by
  let n := cell h t
  let u := node h n
  have hu : 0 ≤ u := node_nonneg hh _
  have hl : u ≤ t := (in_cell hh ht).1
  have hg := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hi
  have ha : IntervalIntegrable g volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr (hi.mono_set (Icc_subset_Icc_right hl))
  have hf := (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr
    (time_integrable hh (slope h f) u)
  have h1 : |f n - f 0 - ∫ s in 0..u, g s| ≤ C * Real.sqrt h * t := by
    rw [← slope_integral hh,← intervalIntegral.integral_sub hf ha,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * Real.sqrt h) ?_).trans ?_
    swap
    · rw [sub_zero,abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    · intro s hs
      rw [uIoc_of_le hu] at hs
      rw [Real.norm_eq_abs,interpolate,slope,div_sub' hh.ne',abs_div,abs_of_pos hh,
        div_le_iff₀ hh,mul_right_comm C]
      exact he s hs.1.le
  have h2 : |∫ s in u..t, g s| ≤ D * h := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D)
      (fun s _ => by rw [Real.norm_eq_abs]; exact hb s)).trans ?_
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (node_error hh ht) hD
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_add_adjacent_intervals ha (ha.symm.trans hg),← sub_sub]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem cell_increment (hh : 0 < h) (hC : 0 ≤ C)
    (hf : ∀ n, |f (n+1) - f n| ≤ C * h) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (f (cell h s)) (f (cell h t)) ≤ C * (dist s t + h) := by
  have haux {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : x ≤ y) :
      dist (f (cell h x)) (f (cell h y)) ≤ C * (dist x y + h) := by
    let a := cell h x
    let b := cell h y
    have hab : a ≤ b := cell_mono hh hle
    have he : node h b - node h a ≤ dist x y + h := by
      have h1 : node h b ≤ y := (in_cell hh hy).1
      have h2 : x < node h (a+1) := (in_cell hh hx).2
      rw [node_succ] at h2
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    have hd := dist_le_range_sum_dist (fun i => f (a+i)) (b-a)
    rw [Nat.add_zero,Nat.add_sub_of_le hab] at hd
    refine hd.trans ((Finset.sum_le_sum (g := fun _ => C*h) ?_).trans ?_)
    · intro i _
      rw [dist_comm,Real.dist_eq,← Nat.add_assoc]
      exact hf _
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_sub hab]
      exact (show ((b:ℝ) - a) * (C*h) = C * (node h b - node h a) by unfold node; ring).le.trans
        (mul_le_mul_of_nonneg_left he hC)
  rcases le_total s t with h | h
  · exact haux hs ht h
  rw [dist_comm,dist_comm s t]
  exact haux ht hs h


end
end JabinWang.JFA.Split
