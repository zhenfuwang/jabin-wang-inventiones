import JabinWang.JFA.SliceLimit
import JabinWang.JFA.WalkMoment

/-!
# A probability reference for the joint position-velocity law

The order in the initial moment is arbitrary. The reference has an
integrable algebraic tail and a logarithm whose square grows more
slowly than every positive power.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ENNReal Topology

variable {k : ℝ}

private theorem log_growth {r : ℝ} (hr : 0 ≤ r) (hk : 0 < k) :
    Real.log (1+r) ≤ 1 + r^k / k := by
  rcases le_total r 1 with he|he
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1+r by positivity)
    linarith [show 0 ≤ r^k / k by positivity]
  have hh := Real.log_le_log (show 0 < 1+r by positivity) (show 1+r ≤ 2*r by linarith)
  have hp : 0 < r := zero_lt_one.trans_le he
  rw [Real.log_mul (by norm_num) hp.ne'] at hh
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp k)
  rw [Real.log_rpow hp] at h
  have h1 : Real.log r ≤ r^k / k := (le_div_iff₀ hk).mpr (by linarith)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem log_scale_sq {a Z : ℝ} (ha : 0 < a) (hZ : 0 < Z) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      (Real.log ((1+r)^(-a) / Z))^2 ≤ (1 + r^(2*k)) * C := by
  let b := a + |Real.log Z|
  let c := a / k
  refine ⟨2*b^2 + 2*c^2,by positivity,fun r hr => ?_⟩
  have hp : 0 < 1 + r := by positivity
  have ht : |Real.log ((1+r)^(-a) / Z)| ≤ b + c*r^k := by
    rw [Real.log_div (Real.rpow_pos_of_pos hp _).ne' hZ.ne', Real.log_rpow hp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_neg,abs_of_pos ha,
      abs_of_nonneg (Real.log_nonneg (show 1 ≤ 1+r by linarith))]
    have he := mul_le_mul_of_nonneg_left (log_growth hr hk) ha.le
    unfold b c
    rw [div_mul_eq_mul_div]
    rw [mul_add, mul_div_assoc'] at he
    linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  have he : r^(2*k) = (r^k)^2 := by
    simpa only [Nat.cast_ofNat,mul_comm k] using Real.rpow_mul_natCast hr k 2
  rw [sq_abs] at hs
  rw [he]
  nlinarith only [hs,sq_nonneg (b-c*r^k),sq_nonneg c,sq_nonneg (b*r^k)]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [BorelSpace Y] [FiniteDimensional ℝ Y]
    {m m₀ : Measure Y} [m₀.IsAddHaarMeasure] {p : Y → ℝ}

theorem polynomial_base (hp : Density m p) (hm : m ≤ m₀) (hk : 0 < k) :
    ∃ G : Weighting m, Density m G.g ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ y, G.logSq y ≤ (1 + ‖y‖^(2*k)) * C := by
  let f := fun y : Y => (1 + ‖y‖)^(-decay Y)
  have hf : Integrable f m := (integrable_one_add_norm (μ := m₀) (r := decay Y)
    (by unfold decay; linarith)).mono_measure hm
  have hpos (y) : 0 < f y := Real.rpow_pos_of_pos (by positivity) _
  have hfm : Measurable f := by unfold f; fun_prop
  let Z := ∫ y, f y ∂m
  have hZ : 0 < Z := by
    refine (integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) hf).mpr ?_
    have hs : Function.support f = univ := Set.eq_univ_of_forall fun y => (hpos y).ne'
    rw [hs,Measure.measure_univ_pos]
    intro he
    have h := hp.mass
    simp [he] at h
  let G : Weighting m := ⟨fun y => f y / Z,hfm.div_const _,fun y => div_pos (hpos y) hZ⟩
  obtain ⟨C,hC,h⟩ := log_scale_sq (decay_pos Y) hZ hk
  refine ⟨G,⟨G.measurable,fun y => (G.positive y).le,?_⟩,C,hC,fun y => h _ (norm_nonneg y)⟩
  change (∫ y, f y / Z ∂m) = 1
  rw [integral_div]
  exact div_self hZ.ne'

end
end JabinWang.JFA.Split
