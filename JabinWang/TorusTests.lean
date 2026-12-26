import JabinWang.TorusMeasure
import JabinWang.PeriodicSmoothing

/-!
# Smooth periodic tests on the unit torus

Work with periodic lifts to Euclidean space and integrate over the
half-open unit cell. The particle equation only needs to be tested on
sums of a smooth one-particle function. All derivatives in this class
are computed from the scalar test by Fréchet differentiation.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Invariance under the integer lattice in the space variables. -/
def SpacePeriodic (f : ℝ × Cell d → ℝ) : Prop :=
  ∀ a : Fin d → ℤ, Function.Periodic f (0, fun j => (a j : ℝ))

/-- A coordinate vector on space-time with zero time component. -/
noncomputable def spaceAxis (j : Fin d) : ℝ × Cell d :=
  (0, Pi.single j 1)

/-- Directional partial derivative of the periodic lift. -/
noncomputable def spacePartial (j : Fin d) (f : ℝ × Cell d → ℝ) (z : ℝ × Cell d) : ℝ :=
  fderiv ℝ f z (spaceAxis j)

/-- One-particle test with its time derivative, gradient and spatial Hessian. -/
noncomputable def classicalTest (e : Fin d → E) (f : ℝ × Cell d → ℝ) :
    ParticleTest (Cell d) E d where
  value q x := f (q, x)
  dt z := fderiv ℝ f z (1, 0)
  grad z := ∑ j, spacePartial j f z • e j
  hessian k :=
    let j := finProdFinEquiv.symm k
    spacePartial j.2 (spacePartial j.1 f)

/-- Test (6) on sums of smooth periodic functions. The second derivative
is computed by varying only the selected particle in the gradient field. -/
noncomputable def torusTests (N : ℕ) (e : Fin d → E) : LiouvilleTests (Cell d) E N d where
  admissible T := ∃ f : ℝ × Cell d → ℝ,
    ContDiff ℝ ∞ f ∧ SpacePeriodic f ∧ T = (classicalTest e f).lift N
  hessian T i k z :=
    let j := finProdFinEquiv.symm k
    spacePartial j.2 (fun w =>
      ⟪T.grad i (w.1, Function.update z.2 i w.2), e j.1⟫) (timePosition i z)

/-- The Hessian block of the lifted test is the corresponding
one-particle Hessian, with no particle-count factor. -/
theorem torusTests_hessian {e : Fin d → E} (he : Orthonormal ℝ e)
    (f : ℝ × Cell d → ℝ) (i : Fin N) (k : Fin (d * d)) :
    (torusTests N e).hessian ((classicalTest e f).lift N) i k =
      (classicalTest e f).hessian k ∘ timePosition i := by
  funext z
  simp [torusTests, ParticleTest.lift, classicalTest, timePosition, sum_inner,
    real_inner_smul_left, orthonormal_iff_ite.mp he]

/-- Data for weak time and space derivatives of a periodic function.
A global lift allows convolution across the two time traces. -/
structure PeriodicDerivatives (f a : ℝ × Cell d → ℝ)
    (g : Fin d → ℝ × Cell d → ℝ) (H : Fin (d * d) → ℝ × Cell d → ℝ) : Prop where
  continuous : Continuous f
  periodic : SpacePeriodic f
  time_integrable : LocallyIntegrable a (cellTimeVolume d)
  grad_integrable : ∀ k, LocallyIntegrable (g k) (cellTimeVolume d)
  hess_integrable : ∀ k, LocallyIntegrable (H k) (cellTimeVolume d)
  time : WeakPartial (cellTimeVolume d) f a (1, 0)
  grad : ∀ j, WeakPartial (cellTimeVolume d) f (g j) (spaceAxis j)
  hess : ∀ k, let j := finProdFinEquiv.symm k
              WeakPartial (cellTimeVolume d) (g j.1) (H k) (spaceAxis j.2)

namespace PeriodicDerivatives
variable {f a : ℝ × Cell d → ℝ} {g : Fin d → ℝ × Cell d → ℝ}
  {H : Fin (d * d) → ℝ × Cell d → ℝ}
  (h : PeriodicDerivatives f a g H) (e : Fin d → E)

include h

theorem admissible (N n : ℕ) :
    (torusTests N e).admissible ((classicalTest e (smoothSeq (cellTimeVolume d) f n)).lift N) :=
  ⟨_, smoothSeq_smooth h.continuous.locallyIntegrable n,
    fun b => smoothSeq_periodic (h.periodic b) n, rfl⟩

theorem time_eq (n : ℕ) :
    (classicalTest e (smoothSeq (cellTimeVolume d) f n)).dt =
      smoothSeq (cellTimeVolume d) a n :=
  funext (h.time.smoothSeq h.continuous.locallyIntegrable n)

theorem grad_eq (n : ℕ) :
    (classicalTest e (smoothSeq (cellTimeVolume d) f n)).grad =
      fun z => ∑ j, smoothSeq (cellTimeVolume d) (g j) n z • e j := by
  funext z
  simp only [classicalTest, spacePartial]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun c : ℝ => c • e j) ((h.grad j).smoothSeq h.continuous.locallyIntegrable n z)

theorem hessian_eq (n : ℕ) (k : Fin (d * d)) :
    (classicalTest e (smoothSeq (cellTimeVolume d) f n)).hessian k =
      smoothSeq (cellTimeVolume d) (H k) n := by
  let j := finProdFinEquiv.symm k
  have hg : spacePartial j.1 (smoothSeq (cellTimeVolume d) f n) =
      smoothSeq (cellTimeVolume d) (g j.1) n :=
    funext ((h.grad j.1).smoothSeq h.continuous.locallyIntegrable n)
  change spacePartial j.2 (spacePartial j.1 _) = _
  rw [hg]
  exact funext ((h.hess k).smoothSeq (h.grad_integrable j.1) n)

end PeriodicDerivatives
end JabinWang
