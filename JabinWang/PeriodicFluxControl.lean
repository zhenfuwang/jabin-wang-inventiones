import JabinWang.PeriodicEntropySlope

/-!
# Logarithmic testing with a vanishing density floor
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {a : Axis N d} {A B δ : ℝ}

variable {J : Axis N d → Config N d → ℝ} {ε : ℝ}

/-- The floor is chosen as the square of the error in the commutation
of the flux with averaging. This makes both error terms first order
in that parameter, even where the averaged density vanishes. -/
theorem score_error {u v j b : ℝ} (hu : 0 ≤ u) (he : 0 ≤ ε)
    (hb : |b| ≤ B) (hj : |j - b * u| ≤ ε * u) :
    (u + ε^2) * v * b - v * j ≤
      ε * ((1+B) * ((u + ε^2) * v^2) + u + B) := by
  have hB := (abs_nonneg b).trans hb
  have hf (x : ℝ) : |x| ≤ x^2 + 1 := by
    nlinarith only [sq_nonneg (|x| - 1), sq_abs x, sq_nonneg x]
  have ha : v * -(j-b*u) ≤ ε * u * (v^2 + 1) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg,mul_comm]
    exact mul_le_mul hj (hf v) (abs_nonneg _) (mul_nonneg he hu)
  have hc : ε * v * b ≤ B * ((ε*v)^2 + 1) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul hb (hf _) (abs_nonneg _) hB
  have hd : 0 ≤ ε * (ε^2 * v^2 + B * u * v^2) := by positivity
  linarith only [ha, mul_le_mul_of_nonneg_left hc he, hd]

theorem flux_component (hq : JointPeriodicTest q) (hp : ∀ x, 0 ≤ q x)
    (hm : (∫ x, q x ∂base N d) = 1) (hε : 0 < ε) (ha : FisherBound q a A)
    (hb : JointPeriodicTest (b a)) (hj : JointPeriodicTest (J a))
    (hB : ∀ x, |b a x| ≤ B) (hc : ∀ x, |J a x - b a x * q x| ≤ ε * q x) :
    (∫ x, grad a q x * b a x ∂base N d) -
      (∫ x, floorScore (ε^2) q a x * J a x ∂base N d) ≤
      ε * (1+B) * (A+1) := by
  let v := floorScore (ε^2) q a
  have hpos (x) : 0 < q x + ε^2 := add_pos_of_nonneg_of_pos (hp x) (pow_pos hε _)
  have hr := hq.add (JointPeriodicTest.const (ε^2))
  have hv : JointPeriodicTest v := score_test hr hpos a
  have hu := hr.mul (hv.pow 2)
  have hw := (JointPeriodicTest.const (1+B)).mul hu
  have hx := ((hw.add hq).add (JointPeriodicTest.const B)).integral
  have hI := (ha.add_const hq.integral (sq_nonneg ε)).score_le hr hpos
  have hD := (abs_nonneg _).trans (hB 0)
  rw [← integral_sub ((grad_test hq a).mul hb).integral (hv.mul hj).integral]
  refine le_trans (integral_mono (((grad_test hq a).mul hb).sub (hv.mul hj) |>.integral)
    (hx.const_mul ε) (fun x => ?_)) ?_
  · exact (by rw [← floor_times_score hq hpos a x]
              exact score_error (v := v x) (hp x) hε.le (hB x) (hc x))
  rw [integral_const_mul, integral_add (hw.add hq).integral (integrable_const B),
    integral_add hw.integral hq.integral,integral_const_mul,hm]
  rw [show (∫ _x, B ∂base N d) = B by simp]
  unfold v floorScore
  linarith only [mul_le_mul_of_nonneg_left hI (show 0 ≤ ε*(1+B) by positivity)]

/-- The comparison uses only a dual bound for each directional Fisher
information, so it is stable under mixing two weak laws. -/
theorem entropySlope_lower {C : Axis N d → ℝ}
    (hq : JointPeriodicTest q) (hp : ∀ x, 0 ≤ q x)
    (hm : (∫ x, q x ∂base N d) = 1) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (ha : ∀ a, FisherBound q a (C a)) (hb : ∀ a, JointPeriodicTest (b a))
    (hj : ∀ a, JointPeriodicTest (J a))
    (hB : ∀ a x, |b a x| ≤ B) (hc : ∀ a x, |J a x - b a x * q x| ≤ ε * q x) :
    -(∫ x, q x * divergence b x ∂base N d) - σ * (∑ a, C a) -
        ε * (1+B) * ((∑ a, C a) + Fintype.card (Axis N d)) ≤
      entropySlope (ε^2) q (forward σ q J) := by
  have hu := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    flux_component hq hp hm hε (ha a) (hb a) (hj a) (hB a) (hc a)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one] at hu
  have hpos (x) : 0 < q x + ε^2 := add_pos_of_nonneg_of_pos (hp x) (pow_pos hε _)
  have hr := hq.add (JointPeriodicTest.const (ε^2))
  have hv := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    ((ha a).add_const hq.integral (sq_nonneg ε)).score_le hr hpos
  rw [entropySlope_forward hq hpos hj, test_divergence hq hb]
  unfold floorScore at *
  linarith only [hu, mul_le_mul_of_nonneg_left hv hσ]

end PeriodicFlow

end JabinWang
