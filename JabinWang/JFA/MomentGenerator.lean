import JabinWang.JFA.MomentTest

/-!
# Upper bounds for the kinetic generator on phase moments
-/

namespace JabinWang.JFA
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {d : ℕ} {k M R τ C : ℝ} {b : V} (n : ℕ)

def momentRate (d : ℕ) (k M R : ℝ) :=
  2*k*(1+M) + R*(2*k*d + 4*(k+2)*k)

def generator (d n : ℕ) (k τ : ℝ) (z : Phase V) (b : V) :=
  2 * capFirst n k (phaseRadius z) * (⟪z.1,z.2⟫ + ⟪z.2,b⟫) +
    τ * (2 * capFirst n k (phaseRadius z) * d + 4 * capSecond n k (phaseRadius z) * ‖z.2‖^2)

def discounted (d n : ℕ) (k τ C : ℝ) (u : Point V) (b : V) :=
  Real.exp (-C*u.1) * (generator d n k τ u.2 b - C * capPower n k (radTime u))

theorem momentRate_nonneg (d : ℕ) (hk : 0 ≤ k) (hm : 0 ≤ M) (hR : 0 ≤ R) :
    0 ≤ momentRate d k M R := by unfold momentRate; positivity

theorem generator_bound (d : ℕ) (hk : 0 ≤ k) (hτ : τ ∈ Set.Icc 0 R)
    (z : Phase V) (hb : ‖b‖ ≤ M) :
    |generator d n k τ z b| ≤ momentRate d k M R * capPower n k (phaseRadius z) := by
  have hr := phaseRadius_pos z
  have hv : ‖z.2‖^2 ≤ phaseRadius z := by unfold phaseRadius; linarith [sq_nonneg ‖z.1‖]
  have hm := (norm_nonneg _).trans hb
  have h₁ := capFirst_bound n hk hr
  have h₁' := (le_mul_of_one_le_right (abs_nonneg _) (phaseRadius_one z)).trans h₁
  have h₂ := (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans (capSecond_bound n hk hr)
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left h₁' (by positivity))
  unfold generator momentRate
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left (transport_radius z hb) (by positivity :
      0 ≤ 2 * |capFirst n k (phaseRadius z)|)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1+M by positivity)]
  · rw [abs_mul,abs_of_nonneg hτ.1,mul_assoc R]
    refine mul_le_mul hτ.2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (hτ.1.trans hτ.2)
    rw [abs_mul,abs_mul,abs_mul (4 * _),abs_mul (4:ℝ),
      abs_of_nonneg (sq_nonneg ‖z.2‖),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),
      abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith only [mul_le_mul_of_nonneg_right h₁' (Nat.cast_nonneg (α := ℝ) d),h₂']

theorem discounted_bound (d : ℕ) (hk : 0 ≤ k) (hτ : τ ∈ Set.Icc 0 R)
    (u : Point V) (hu : 0 ≤ u.1) (hb : ‖b‖ ≤ M) :
    discounted d n k τ (momentRate d k M R) u b ≤ 0 ∧
    ‖discounted d n k τ (momentRate d k M R) u b‖ ≤
      2 * momentRate d k M R * ((level n)⁻¹ ^ k) := by
  have hc := momentRate_nonneg d hk ((norm_nonneg _).trans hb) (hτ.1.trans hτ.2)
  have hp := capPower_pos n k (phaseRadius_pos u.2)
  have ha := generator_bound n d hk hτ u.2 hb
  have he : Real.exp (-(momentRate d k M R)*u.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hu)
  unfold discounted radTime
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (sub_nonpos.mpr ((le_abs_self _).trans ha)),?_⟩
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ((abs_sub _ _).trans ?_)
  rw [abs_of_nonneg (mul_nonneg hc hp.le)]
  linarith only [ha,mul_le_mul_of_nonneg_left (capPower_bound n hk (phaseRadius_pos u.2)) hc]

variable {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem moment_cancellation (e : OrthonormalBasis (Fin d) ℝ V)
    (X : Coordinates ι Y V) (a U : ℝ → Y → ι → V) (τ : ℝ) (i : ι) (w : ℝ × Y) :
    material X a U τ i (momentTest n k C) w - τ * byParts X U i e (momentVector n k C) w =
      discounted d n k τ C (X.view i w) (a w.1 w.2 i) := by
  rw [material,byParts,momentTest_derivative,divV_momentVector]
  have h : (X.site w.2 i).2 = (X.view i w).2.2 := rfl
  simp only [h,momentVector,discounted,generator,radTime,real_inner_smul_right,
    inner_sub_right,real_inner_comm (U w.1 w.2 i)]
  ring

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem discounted_measurable (d : ℕ) (k τ C : ℝ) :
    Measurable (Function.uncurry (discounted (V := V) d n k τ C)) := by
  unfold discounted generator radTime capSecond capFirst capPower phaseRadius
  simp only [Function.uncurry_def]
  fun_prop

end
end JabinWang.JFA
