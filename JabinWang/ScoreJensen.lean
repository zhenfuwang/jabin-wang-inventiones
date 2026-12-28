import JabinWang.WeightedScoreSlice

/-!
# A power inequality for a weighted average with an extra mass at zero
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

namespace ScoreSmoothing

theorem tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ((n:ℝ)+1) * a ^ n * (b-a) ≤ b ^ (n+1) - a ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ (b-a) * (b ^ (n+1) - a ^ (n+1)) := by
      rcases le_total a b with hl | hl
      · exact mul_nonneg (sub_nonneg.mpr hl)
          (sub_nonneg.mpr (pow_le_pow_left₀ ha hl _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
          (sub_nonpos.mpr (pow_le_pow_left₀ hb hl _))
    push_cast
    simp only [pow_succ] at h ih ⊢
    linarith only [h,mul_le_mul_of_nonneg_left ih ha]

/-- A denominator larger than the total weight only lowers the
perspective of a positive power. In particular, no positive lower
bound on the weights is required. -/
theorem power_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w f : X → ℝ} {A a : ℝ} (hn : 0 < n)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) (ha : 0 ≤ a)
    (hi : Integrable w μ) (hj : Integrable (fun x => w x * f x) μ)
    (hk : Integrable (fun x => w x * f x ^ n) μ)
    (hA : (∫ x, w x ∂μ) ≤ A) (hu : A * a ≤ ∫ x, w x * f x ∂μ) :
    A * a ^ n ≤ ∫ x, w x * f x ^ n ∂μ := by
  cases n with
  | zero => omega
  | succ m =>
    let L := ((m:ℝ)+1) * a ^ m
    have hL : 0 ≤ L := by unfold L; positivity
    have hs := integral_mono_ae ((hj.sub (hi.mul_const a)).const_mul L)
      (hk.sub (hi.mul_const (a ^ (m+1)))) (by
        filter_upwards [hw] with x hx
        dsimp only [L,Pi.sub_apply]
        linarith only [mul_le_mul_of_nonneg_left (tangent ha (hf x) m) hx])
    simp only [Pi.sub_apply] at hs
    rw [integral_const_mul, integral_sub hj (hi.mul_const _), integral_sub hk (hi.mul_const _),
      integral_mul_const, integral_mul_const] at hs
    have h₁ : L * ((A - ∫ x, w x ∂μ) * a) ≤
        L * ((∫ x, w x * f x ∂μ) - (∫ x, w x ∂μ) * a) :=
      mul_le_mul_of_nonneg_left (by rw [sub_mul]; exact sub_le_sub hu le_rfl) hL
    have h₂ : a ^ (m+1) ≤ L * a := by
      unfold L
      rw [pow_succ, mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by simp)
    linarith only [h₁.trans hs, mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hA)]

end ScoreSmoothing

end
end Inviscid
end JabinWang
