import JabinWang.JFA.CanonicalFrame
import JabinWang.JFA.MovingTail
import JabinWang.JFA.TimeExtension

/-!
# The second-order distributional kinetic equation

The equation acts on compact tests through free streaming, drift and a
sum of second derivatives in the velocity coordinates. It contains no
derivative of the solution. The score is specified separately, as part
of the meaning of the entropy dissipation when diffusion is positive.
-/

namespace JabinWang.JFA
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {ι Y V : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Coordinates ι Y V} {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {ψ : ℝ × Y → ℝ} {U b : ℝ → Y → ι → V} {τ T : ℝ}

def velocityTest (X : Coordinates ι Y V) (i : ι) (a : V)
    (ψ : ℝ × Y → ℝ) (w : ℝ × Y) :=
  fderiv ℝ ψ w (0,X.kick i a)

def laplacianTest (X : Coordinates ι Y V) (e : OrthonormalBasis (Fin d) ℝ V)
    (ψ : ℝ × Y → ℝ) (w : ℝ × Y) :=
  ∑ i, ∑ j, velocityTest X i (e j) (velocityTest X i (e j) ψ) w

def kineticOp (X : Coordinates ι Y V) (e : OrthonormalBasis (Fin d) ℝ V)
    (b : ℝ → Y → ι → V) (τ : ℝ) (ψ : ℝ × Y → ℝ) (w : ℝ × Y) :=
  fderiv ℝ ψ w (1,X.move w.2 (b w.1 w.2)) + τ * laplacianTest X e ψ w

def scoreOp (X : Coordinates ι Y V) (U : ℝ → Y → ι → V)
    (i : ι) (a : V) (ψ : ℝ × Y → ℝ) : ℝ × Y → ℝ :=
  weakOp (fun _ => (0,X.kick i a)) (fun w => ⟪U w.1 w.2 i,a⟫) ψ

omit [Fintype ι] in
theorem velocityTest_smooth (X : Coordinates ι Y V) (i : ι) (a : V)
    (hd : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (velocityTest X i a ψ) :=
  (hd.fderiv_right (by simp)).clm_apply contDiff_const

omit [Fintype ι] in
theorem velocityTest_compact (X : Coordinates ι Y V) (i : ι) (a : V)
    (hs : HasCompactSupport ψ) : HasCompactSupport (velocityTest X i a ψ) :=
  hs.fderiv_apply ℝ _

theorem CanonicalFrame.kineticOp_eq (h : CanonicalFrame X) (e : OrthonormalBasis (Fin d) ℝ V)
    (b U : ℝ → Y → ι → V) (τ : ℝ) (ψ : ℝ × Y → ℝ) (w : ℝ × Y) :
    kineticOp X e b τ ψ w =
      weakOp (X.velocity b U τ) (fun _ => 0) ψ w +
      τ * ∑ i, ∑ j, scoreOp X U i (e j) (velocityTest X i (e j) ψ) w := by
  simp only [kineticOp,scoreOp,weakOp,Coordinates.velocity,laplacianTest,velocityTest,
    zero_mul,add_zero,Finset.sum_add_distrib]
  rw [h.directions e]
  ring

variable [MeasurableSpace Y]

/-- Compact space-time tests with the two endpoint pairings. -/
def KineticPDE (X : Coordinates ι Y V) (m : Measure Y) (e : OrthonormalBasis (Fin d) ℝ V)
    (p : ℝ → Y → ℝ) (b : ℝ → Y → ι → V) (τ T : ℝ) (B : Boundary Y := .free Y) : Prop :=
  ∀ ψ : ℝ × Y → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → B.Glued ψ →
    ∀ t ∈ Icc 0 T, pairing m p ψ t - pairing m p ψ 0 =
      ∫ w, kineticOp X e b τ ψ w ∂flow m p t

/-- Velocity score of a weak solution for positive diffusivity. For
zero diffusivity the distributional derivative is not required. -/
structure FluxScore (X : Coordinates ι Y V) (m : Measure Y)
    (p : ℝ → Y → ℝ) (U : ℝ → Y → ι → V) (τ T : ℝ) [MeasurableSpace V] : Prop where
  measurable : ∀ i, Measurable (fun w : ℝ × Y => U w.1 w.2 i)
  derivative : 0 < τ → ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ i a,
    WeakPartial m (p t) (fun y => p t y * ⟪U t y i,a⟫) (X.kick i a)

end
end JabinWang.JFA
