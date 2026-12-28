import JabinWang.PeriodicEntropyChain
import JabinWang.PeriodicFluxControl
import JabinWang.JointApproximation

/-!
# Controlling entropy production by averaging at a fixed resolution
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

/-- The supports need only resolve the smooth drift and its divergence.
For instance, a kernel may be constant along coordinates which appear
in neither of them. -/
structure Resolution (k : Config N d → ℝ) (b : Axis N d → Config N d → ℝ) (ε : ℝ)
    : Prop extends Averaging k where
  drift : ∀ a x y, k (x-y) ≠ 0 → |b a x - b a y| ≤ ε
  div : ∀ x y, k (x-y) ≠ 0 → |divergence b x - divergence b y| ≤ ε

theorem bump_resolution (hb : ∀ a, JointPeriodicTest (b a)) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Resolution (bump N d n) b ε := by
  filter_upwards [eventually_all.mpr (fun a => close_of_bump (hb a) hε),
    close_of_bump (divergence_test hb) hε] with n hn hd
  exact ⟨bump_averaging N d n,hn,hd⟩

theorem Averaging.expectation (hk : Averaging k) (hf : JointPeriodicTest φ)
    (hn : ∀ x y, k (x-y) ≠ 0 → |φ x - φ y| ≤ ε)
    (hp : ∀ x, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1) :
    |(∫ x, convolve k p x * φ x ∂base N d) - ∫ x, p x * φ x ∂base N d| ≤ ε := by
  have hi := integrable_of_integral_eq_one hm
  rw [hk.adjoint hi hf.integral, ← integral_sub ((convolve_test hk.test hf.integral).weighted hi)
    (hf.weighted hi), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const ε) (ae_of_all _ fun x => ?_)).trans_eq
    (by rw [integral_mul_const,hm,one_mul])
  dsimp only
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (hp x),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hk.approx hf hn x) (hp x)

theorem Resolution.lower (hk : Resolution k b ε) (hb : ∀ a, JointPeriodicTest (b a))
    (hB : ∀ a x, |b a x| ≤ B) (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hp : ∀ x, 0 ≤ p x) (hm : (∫ x, p x ∂base N d) = 1)
    {C : Axis N d → ℝ} (ha : ∀ a, FisherBound p a (C a)) :
    -(∫ x, p x * divergence b x ∂base N d) - σ * (∑ a, C a) -
      ε * (1 + (1+B) * ((∑ a, C a) + Fintype.card (Axis N d))) ≤
      entropySlope (ε^2) (convolve k p) (forward σ (convolve k p) (current k p b)) := by
  have hi := integrable_of_integral_eq_one hm
  have hv := hk.toAveraging.expectation (divergence_test hb) hk.div hp hm
  have hu := entropySlope_lower (convolve_test hk.test hi) (convolve_nonneg hk.positive hp)
    ((hk.toAveraging.conserve hi).trans hm) hε hσ
    (fun a => (ha a).convolve hk.toAveraging hi hp) hb (current_test hk.test hi hb) hB
    (fun a => hk.toAveraging.flux (hb a) (hk.drift a) hi hp)
  linarith only [hu,(abs_le.mp hv).2]

end PeriodicFlow

end JabinWang
