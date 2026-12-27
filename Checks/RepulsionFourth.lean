import Checks.RepulsionMode
import JabinWang.Theorem3
import JabinWang.VariationMoment
import JabinWang.ConfigurationCalculus

/-!
# A fourth moment for the observed pair statistic from Theorem 3
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

noncomputable def momentBound := √(384 * (exp 1)^8)

theorem momentBound_pos : 0 < momentBound := by unfold momentBound; positivity

private theorem fourth_add (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
  have hh := pow_le_pow_left₀ (sq_nonneg _) h 2
  linarith only [hh,sq_nonneg (x^2-y^2)]

theorem fourth_moment (hN : 0 < N) (j : Fin d) :
    (∫ x, (1 - potential j x)^4 ∂base N d) ≤ momentBound^2 := by
  let f := fun (g : Cell d → ℝ) (x : Fin N → Cell d) => (tensorSum N g x)^2 / N
  have hi (g : Cell d → ℝ) (hg : CenteredMode (torusVolume d) g) :
      Integrable (fun x => f g x ^ 4) (base N d) := by
    simp only [f, div_pow,← pow_mul]
    exact (((hg.observable.tensorSum N).pow _).integrable _).div_const _
  have hm (g : Cell d → ℝ) (hg : CenteredMode (torusVolume d) g) :
      (∫ x, f g x ^ 4 ∂base N d) ≤ 24 * (exp 1)^8 := by
    have hh := interactionEnergy_moment_le (μ := torusVolume d) (ψ := fun _ y => g y)
      (hg.measurable.comp measurable_snd) zero_le_one (fun _ => hg.bound)
      (fun _ => hg.mean) (⟨0,hN⟩ : Fin N) 4
    rw [show Nat.factorial 4 = 24 by decide, Nat.cast_ofNat, mul_one, ← pow_mul] at hh
    unfold f tensorSum
    unfold interactionEnergy at hh
    linarith only [hh]
  have ht := (JointPeriodicTest.const 1).sub (potential_test (N := N) j)
  have hc := hi _ (cos_mode j)
  have hs := hi _ (sin_mode j)
  have h : (∫ x, (1-potential j x)^4 ∂base N d) ≤
      8 * ((∫ x, f (cosinePotential j) x ^ 4 ∂base N d) +
        (∫ x, f (sine j) x ^ 4 ∂base N d)) := by
    rw [← integral_add hc hs,← integral_const_mul]
    refine integral_mono (ht.pow 4).integral ((hc.add hs).const_mul _) fun x => ?_
    dsimp only
    rw [deficit,add_div]
    exact fourth_add _ _
  rw [momentBound,Real.sq_sqrt (by positivity)]
  linarith only [h,hm _ (cos_mode j),hm _ (sin_mode j)]

end Checks.Repulsion

end JabinWang
