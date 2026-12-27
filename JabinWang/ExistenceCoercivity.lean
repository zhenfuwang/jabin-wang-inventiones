import JabinWang.ExistenceProduction

/-!
# Controlling all derivative coordinates by entropy production
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*}

theorem young_action {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ) (w U : ℝ) :
    w * U ≤ σ / 2 * action p w + p * (U ^ 2 / (2 * σ)) := by
  have hh := mul_le_mul_of_nonneg_left (action_support hp w (U / σ)) (half_pos hσ).le
  have he : σ / 2 * (w * (2 * (U / σ)) - p * (U / σ) ^ 2) =
      w * U - p * (U ^ 2 / (2 * σ)) := by
    field_simp
  rw [he] at hh
  exact sub_le_iff_le_add.mp hh

namespace Production

variable [Fintype J] (P : Production μ J)

noncomputable def lower (x : Ω) := P.f x - ∑ j, P.U j x ^ 2 / (2 * P.σ)

theorem lower_bounded : MemLp P.lower ∞ μ := by
  apply P.divergence.sub
  refine memLp_finset_sum _ fun j _ => ?_
  simp only [pow_two, div_eq_mul_inv]
  exact (bounded_product (P.potential j) (P.potential j)).mul_const _

theorem pointwise (u : Trial μ J) (x : Ω) :
    P.σ / 2 * (∑ j, u.I j x) + u.p x * P.lower x ≤ P.value u.toState x := by
  have h : (∑ j, u.w j x * P.U j x) ≤
      P.σ / 2 * (∑ j, u.I j x) + u.p x * (∑ j, P.U j x ^ 2 / (2 * P.σ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => young_action (u.positive x) P.positive _ _
  unfold lower value
  linarith only [h]

/-- A single constant controls negative production for every trial. -/
def Coercive (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ u : Trial μ J, ∀ᵐ x ∂μ,
    P.σ / 2 * (∑ j, u.I j x) ≤ P.value u.toState x + K * u.p x

theorem coercive : ∃ K, P.Coercive K := by
  obtain ⟨f, he, _, B, hb⟩ := bounded_version P.lower_bounded
  refine ⟨max 0 B, le_max_left _ _, fun u => ?_⟩
  filter_upwards [he] with x hx
  have hneg : -P.lower x ≤ max 0 B := by
    rw [hx]
    exact (neg_le_abs _).trans ((hb x).trans (le_max_right _ _))
  have hh := mul_le_mul_of_nonneg_right hneg (u.nonneg x)
  linarith only [P.pointwise u x, hh]

variable {P} {K : ℝ}

theorem Coercive.integral (h : P.Coercive K) (u : Trial μ J) :
    P.σ / 2 * (∑ j, ∫ x, u.I j x ∂μ) ≤
      (∫ x, P.value u.toState x ∂μ) + K * (∫ x, u.p x ∂μ) := by
  have hi (j) (_ : j ∈ Finset.univ) := u.action j
  have hj := integrable_finset_sum _ hi
  have hg := P.integrable u.finite
  rw [← integral_finset_sum _ hi, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hg (u.mass.const_mul K)]
  exact integral_mono_ae (hj.const_mul _) (hg.add (u.mass.const_mul K)) (h.2 u)

theorem Coercive.weighted (h : P.Coercive K) (u : Trial μ J)
    {A : Ω → ℝ} (ha : Weight μ A) {T : ℝ} (hb : ∀ᵐ x ∂μ, A x ≤ T) :
    -(K * T * (∫ x, u.p x ∂μ)) ≤ ∫ x, P.value u.toState x * A x ∂μ := by
  rw [← neg_mul, ← integral_const_mul]
  refine integral_mono_ae (u.mass.const_mul _) ((P.integrable u.finite).mul_of_top_left
    ha.bounded) ?_
  filter_upwards [h.2 u, ha.nonneg, hb] with x hx hax hbx
  have h0 : 0 ≤ P.σ / 2 * (∑ j, u.I j x) :=
    mul_nonneg (half_pos P.positive).le (Finset.sum_nonneg fun j _ => u.I_nonneg j x)
  have h1 : -(K * u.p x) ≤ P.value u.toState x := by linarith
  have h2 := mul_le_mul_of_nonneg_right hbx (mul_nonneg h.1 (u.nonneg x))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hax)
  linarith only [h2]

end Production

end JabinWang.Existence
