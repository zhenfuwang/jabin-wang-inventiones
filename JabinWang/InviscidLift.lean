import JabinWang.InviscidJoint

/-!
# Lifting a one-body test to a symmetric joint test

The diagonal is absent in (6). A zero representative at the origin
converts the off-diagonal sum into the ordered pair sum with its
original normalization by N.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {K : Fin d → Cell d → ℝ} {φ : ℝ × Cell d → ℝ}

theorem Test.moving (h : Test φ) (N : ℕ) : MovingConfiguration (movingSum N φ) :=
  ⟨movingSum_smooth N h.smooth, movingSum_periodic N h.periodic⟩

theorem invariant_sum (N : ℕ) (φ : ℝ × Cell d → ℝ) : InvariantTest (movingSum N φ) :=
  fun q x π => Equiv.sum_comp π (fun i => φ (q, x i))

theorem Test.drift (h : Test φ) (hz : ∀ j, K j 0 = 0) (z : ℝ × (Fin N → Cell d)) :
    jointDrift K (movingSum N φ) z =
      meanInteraction (pairField K 0 (testGradient φ z.1)) z.2 := by
  unfold jointDrift meanInteraction pairSum
  simp only [← sum_div]
  apply congrArg (· / (N : ℝ))
  apply sum_congr rfl
  intro i _
  let V := pairField K 0 (testGradient φ z.1)
  have hd : V (z.2 i) (z.2 i) = 0 := pairField_self hz rfl _
  rw [← sum_erase_add _ (fun l => V (z.2 i) (z.2 l)) (mem_univ i), hd, add_zero, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [V, movingSum_partial N h.smooth, pairField, testGradient, Pi.zero_apply, add_zero]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem Test.regular (h : Test φ) (he : Orthonormal ℝ e)
    (F : Cell d → E) (τ : ℝ) (z : ℝ × (Fin N → Cell d)) :
    regularParticleTest e F τ (movingSum N φ) z =
      movingSum N (transport e F φ) z + τ * movingSum N (testLap φ) z := by
  have hl : jointLaplacian (fun y => movingSum N φ (z.1, y)) z.2 =
      movingSum N (testLap φ) z := by
    rw [movingSum_laplacian N he h.smooth]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [torusTests_hessian he]
    simp only [classicalTest, Function.comp_apply, timePosition, Equiv.symm_apply_apply]
  have hg (i : Fin N) : (movingTest e (movingSum N φ)).grad i z =
      gradientVector e (testGradient φ) (z.1, z.2 i) := movingSum_grad N e h.smooth z.1 z.2 i
  have hd : deriv (fun s => movingSum N φ (s, z.2)) z.1 = movingSum N (timeDerivative φ) z :=
    movingSum_dt N e h.smooth z.1 z.2
  rw [regularParticleTest, hd, hl]
  simp only [hg, movingSum, transport, sum_add_distrib]
  ring

theorem Test.generator_eq (h : Test φ) (he : Orthonormal ℝ e) (hz : ∀ j, K j 0 = 0)
    (F : Cell d → E) (τ : ℝ) (N : ℕ) :
    jointGenerator e F K τ (movingSum N φ) = generator e F K τ φ := by
  funext z
  rw [jointGenerator, h.regular he, h.drift hz, generator, add_right_comm]

end JabinWang.Inviscid
