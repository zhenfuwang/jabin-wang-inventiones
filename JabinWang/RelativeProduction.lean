import JabinWang.RelativeIdentity
import JabinWang.RelativeMoments

/-!
# A coordinatewise estimate for the relative entropy production
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc)
open scoped ENNReal Topology

namespace RelativeFlow

variable {d : ℕ} {c b C G τ σ K L : ℝ} {p q f g A B : Cell d → ℝ}
  {P Q V W : Fin d → Cell d → ℝ}

private theorem cross {p a x y z u : ℝ} (hp : 0 ≤ p) (hy : |y| ≤ L)
    (hz : |z| ≤ K) :
    a * (p * (y * x)) - z * (u * y) ≤ |a| * L * (p * |x|) + K * L * |u| := by
  have h₁ : a * (p * (y * x)) ≤ |a| * L * (p * |x|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hp]
    calc
      _ = |a| * |y| * (p * |x|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        (mul_nonneg hp (abs_nonneg _))
  have h₂ : -(z * (u * y)) ≤ K * L * |u| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ = |z| * |y| * |u| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hz hy (abs_nonneg _) ((abs_nonneg _).trans hz)) (abs_nonneg _)
  rw [sub_eq_add_neg]
  exact add_le_add h₁ h₂

theorem production_le (hp : State p P c C) (hq : State q Q b G)
    (hv : Divergence V f) (hw : Divergence W g) (hτ : 0 < τ) (σ : ℝ)
    (j : Fin d) (hb : ∀ x, |V j x - W j x| ≤ K) :
    (∫ x, production p q P Q V W τ σ j x ∂torusVolume d) ≤
      -τ * moment p q P Q j ^ 2 + |σ - τ| * (G / b) * moment p q P Q j +
        K * (G / b) * distance p q := by
  have hi := (hp.fisher_integrable hq j).const_mul (-τ)
  have hj := (((hq.score_obs j).mul (hp.gap_obs hq j)).weighted hp.integrable).const_mul (σ - τ)
  have hk := ((hp.value.sub hq.value).mul (hq.score_obs j)).weighted ((hv.sub hw).vector j)
  have hu := ((hp.gap_obs hq j).norm.weighted hp.integrable).const_mul (|σ - τ| * (G / b))
  have hm := ((hp.value.sub hq.value).norm.integrable (torusVolume d)).const_mul (K * (G / b))
  have ht : (∫ x, production p q P Q V W τ σ j x ∂torusVolume d) ≤
      -τ * fisher p q P Q j + (|σ - τ| * (G / b) * moment p q P Q j +
        K * (G / b) * distance p q) := by
    unfold fisher moment distance
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hu hm, ← integral_add hi (hu.add'' hm)]
    refine integral_mono ((hi.add hj).sub hk) (hi.add (hu.add hm)) ?_
    intro x
    rw [production,add_sub_assoc]
    exact add_le_add le_rfl (cross (hp.pos x).le (hq.score_bound j x) (hb x))
  rw [add_assoc]
  exact ht.trans (add_le_add (mul_le_mul_of_nonpos_left (hp.moment_sq hq j)
    (neg_nonpos.mpr hτ.le)) le_rfl)

theorem divergence_le (hp : State p P c C) (hq : State q Q b G)
    (hb : ∀ x, |f x - g x| ≤ K) :
    -(∫ x, (f x - g x) * (p x - q x) ∂torusVolume d) ≤ K * distance p q := by
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs,distance,← integral_const_mul]
  apply norm_integral_le_of_norm_le (((hp.value.sub hq.value).norm.integrable _).const_mul K)
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

end RelativeFlow

end JabinWang
