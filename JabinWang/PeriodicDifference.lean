import JabinWang.PeriodicRemainder
import JabinWang.ConfigurationShift

/-!
# Energy comparison with a translated solution
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {τ : ℝ → Config N d → ℝ} {z : Config N d}
  {J L : Axis N d → Config N d → ℝ} {δ : ℝ}

theorem forward_shift (σ : ℝ) (p : Config N d → ℝ) (J : Axis N d → Config N d → ℝ)
    (z : Config N d) :
    forward σ (fun x => p (x+z)) (fun a x => J a (x+z)) = fun x => forward σ p J (x+z) := by
  funext x
  simp only [forward, lap_sum, divergence, grad_shift]

theorem normSq_shift (hp : JointPeriodicTest p) (z : Config N d) :
    normSq (fun x => p (x+z)) = normSq p := (hp.pow 2).integral_shift z

theorem normSq_add (hp : JointPeriodicTest p) (hq : JointPeriodicTest q) :
    normSq (fun x => p x + q x) ≤ 2 * (normSq p + normSq q) := by
  unfold normSq
  have h := (hp.pow 2).integral
  have h' := (hq.pow 2).integral
  rw [← integral_add h h', ← integral_const_mul]
  exact integral_mono ((hp.add hq).pow 2).integral ((h.add h').const_mul 2)
    fun x => by dsimp only; linarith only [sq_nonneg (p x - q x)]

theorem slope_difference (hσ : 0 < σ) (hb : ∀ a, JointPeriodicTest (b a))
    (hr : ∀ x, -r ≤ divergence b x) (hz : ∀ a, Function.Periodic (b a) z)
    (hp : JointPeriodicTest p) (hq : JointPeriodicTest q)
    (hj : ∀ a, JointPeriodicTest (J a)) (hl : ∀ a, JointPeriodicTest (L a))
    (he : ∀ a x, |J a x - b a x * p x| ≤ δ * p x)
    (he' : ∀ a x, |L a x - b a x * q x| ≤ δ * q x) :
    slope (fun x => p (x+z) - q x) (fun x => forward σ p J (x+z) - forward σ q L x) ≤
      r * normSq (fun x => p (x+z) - q x) + factor N d σ δ * (2 * (normSq p + normSq q)) := by
  have hk (a) := (hj a).shift z
  have hu (a x) :
      |J a (x+z) - L a x - b a x * (p (x+z) - q x)| ≤ δ * (p (x+z) + q x) := by
    have hh := he a (x+z)
    rw [hz a] at hh
    rw [show J a (x+z) - L a x - b a x * (p (x+z) - q x) =
      (J a (x+z) - b a x * p (x+z)) - (L a x - b a x * q x) by ring, mul_add]
    exact (abs_sub _ _).trans (add_le_add hh (he' a x))
  have hh := forward_bound hσ hb hr ((hp.shift z).sub hq) (fun a => (hk a).sub (hl a))
    ((hp.shift z).add hq) hu
  rw [forward_sub (hp.shift z) hq hk hl, forward_shift] at hh
  have hd := normSq_add (hp.shift z) hq
  rw [normSq_shift hp] at hd
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (factor_nonneg _ _ hσ _)))

end PeriodicFlow

end JabinWang
