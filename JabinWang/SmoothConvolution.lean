import JabinWang.MeanVelocity

/-!
# Distributional convolution on smooth reference densities

The reflected test introduces a minus sign in each first derivative.
Consequently the potential formulas for the velocity and divergence
agree with convolution against the original distributions.
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ} {φ : Cell d → ℝ}

/-- The reflected translate used to test a convolution is again periodic. -/
theorem PeriodicTest.reflect (h : PeriodicTest φ) (x : Cell d) :
    PeriodicTest (fun y => φ (x - y)) := by
  refine ⟨h.1.comp (contDiff_const.sub contDiff_id), fun b y => ?_⟩
  simp only [sub_add_eq_sub_sub, (h.2 b).sub_eq]

/-- Differentiating in the integration variable reverses the sign. -/
theorem cellPartial_reflect (h : PeriodicTest φ) (x : Cell d) (j : Fin d) :
    cellPartial j (fun y => φ (x - y)) = fun y => -cellPartial j φ (x - y) := by
  funext y
  have hr : HasFDerivAt (fun y => φ (x - y))
      ((fderiv ℝ φ (x - y)).comp (-ContinuousLinearMap.id ℝ (Cell d))) y :=
    (h.1.differentiable (by simp) _).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  simp [cellPartial, hr.fderiv]

variable {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K q : ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {r : ℝ → Cell d → ℝ}

/-- The velocity built from a kernel split agrees with the action of
each component of the singular kernel on the reflected density. -/
theorem KernelSplit.meanVelocity_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hk : KernelSplit κ W U K) (hr : PeriodicTest (r q))
    (hg : ∀ j, (P q).grad j = cellPartial j (r q)) (e : Fin d → E) (x : Cell d) :
    meanVelocity W U r P e q x = ∑ i, κ i (fun y => r q (x - y)) • e i := by
  unfold meanVelocity
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hk.action i _ (hr.reflect x)]
  simp only [hg, cellPartial_reflect hr, mul_neg, integral_neg, Finset.sum_neg_distrib,
    sub_neg_eq_add]

/-- The divergence formula evaluates the distributional divergence of
the original kernel against the same reflected density. -/
theorem KernelSplit.meanDivergence_eq (hk : KernelSplit κ W U K) (hr : PeriodicTest (r q))
    (hg : ∀ j, (P q).grad j = cellPartial j (r q)) (x : Cell d) :
    meanDivergence U P q x = kernelDiv κ () (fun y => r q (x - y)) := by
  rw [hk.divergence _ (hr.reflect x)]
  simp only [meanDivergence, hg, cellPartial_reflect hr, mul_neg, integral_neg,
    Finset.sum_neg_distrib, neg_neg]

end JabinWang
