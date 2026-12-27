import JabinWang.ExistenceCoercivity
import JabinWang.ExistenceControl

/-!
# Uniform costs from two particular tests
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*} [Fintype J] {P : Production μ J} {K : ℝ}

theorem Production.Coercive.control (hc : P.Coercive K)
    {A : Ω → ℝ} (hA : Weight μ A) {R : ℝ} (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, A x ≤ R)
    {l : Filter (Trial μ J)} {B₁ B₂ : ℝ}
    (first : ∀ᶠ u in l, (∫ x, P.value u.toState x ∂μ) +
      (K + 1) * (∫ x, u.p x ∂μ) ≤ B₁)
    (second : ∀ᶠ u in l, (∫ x, u.H x ∂μ) +
      (∫ x, P.value u.toState x * A x ∂μ) ≤ B₂) : ∃ B, Control l id B := by
  have hs := half_pos P.positive
  have joint : ∀ᶠ u in l, P.σ / 2 * (∑ j, ∫ x, u.I j x ∂μ) +
      (∫ x, u.p x ∂μ) ≤ B₁ := by
    filter_upwards [first] with u hu
    linarith only [hc.integral u, hu]
  have hi (u : Trial μ J) (j : J) : 0 ≤ ∫ x, u.I j x ∂μ := integral_nonneg (u.I_nonneg j)
  have mass : ∀ᶠ u in l, (∫ x, u.p x ∂μ) ≤ B₁ := by
    filter_upwards [joint] with u hu
    exact le_trans (le_add_of_nonneg_left
      (mul_nonneg hs.le (Finset.sum_nonneg fun j _ => hi u j))) hu
  let B := max (max 0 B₁) (max (B₂ + K * R * B₁) (B₁ / (P.σ / 2)))
  refine ⟨B, le_max_of_le_left (le_max_left _ _),
    mass.mono (fun u hu => hu.trans (le_max_of_le_left (le_max_right _ _))), ?_, ?_⟩
  · filter_upwards [mass, second] with u hm he
    apply le_max_of_le_right
    apply le_max_of_le_left
    have hm' := mul_le_mul_of_nonneg_left hm (mul_nonneg hc.1 hR)
    change (∫ x, u.H x ∂μ) ≤ _
    linarith only [he, hc.weighted u hA hb, hm']
  intro j
  filter_upwards [joint] with u hu
  apply le_max_of_le_right
  apply le_max_of_le_right
  change (∫ x, u.I j x ∂μ) ≤ _
  refine le_trans (Finset.single_le_sum (f := fun j => ∫ x, u.I j x ∂μ)
    (fun i _ => hi u i) (Finset.mem_univ j)) ?_
  rw [le_div_iff₀ hs, mul_comm]
  exact le_trans (le_add_of_nonneg_right (integral_nonneg u.nonneg)) hu

end JabinWang.Existence
