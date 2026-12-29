import JabinWang.JFA.WeakRule
import JabinWang.JFA.Drifts

/-!
# Weak kinetic equations on Euclidean phase space

A configuration is either a phase point or a tuple of phase points.
The continuity equation uses the flux b p − τ ∇ᵥ p. The velocity score
is specified in distributions and is only needed when τ is positive.
The tests in both identities have compact support in the full time
and configuration space.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff
noncomputable section

abbrev Phase (V : Type*) := V × V
abbrev Point (V : Type*) := ℝ × Phase V

/-- Maps between configuration and one-particle coordinates. -/
structure Coordinates (ι Y V : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  read : ι → Y →L[ℝ] Phase V
  move : Y → (ι → V) → Y
  kick : ι → V → Y
  continuous_move : Continuous (Function.uncurry move)
  read_move : ∀ y b i, read i (move y b) = ((read i y).2,b i)
  read_kick : ∀ i a, read i (kick i a) = (0,a)

variable {ι V Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def single (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Coordinates Unit (Phase V) V where
  read _ := ContinuousLinearMap.id ℝ _
  move z b := (z.2,b ())
  kick _ a := (0,a)
  continuous_move := continuous_fst.snd.prodMk ((continuous_apply ()).comp continuous_snd)
  read_move _ _ _ := rfl
  read_kick _ _ := rfl

def particles (N : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Coordinates (Fin N) (Fin N → Phase V) V where
  read i := ContinuousLinearMap.proj i
  move z b i := ((z i).2,b i)
  kick i a j := if j = i then (0,a) else 0
  continuous_move := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).snd.prodMk ((continuous_apply i).comp continuous_snd)
  read_move _ _ _ := rfl
  read_kick _ _ := by simp

namespace Coordinates

variable (X : Coordinates ι Y V)

def site (y : Y) (i : ι) := X.read i y

def view (i : ι) : (ℝ × Y) →L[ℝ] Point V :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (X.read i)

/-- Advective field with the diffusive flux written in first order form. -/
def velocity (b U : ℝ → Y → ι → V) (τ : ℝ) (w : ℝ × Y) : ℝ × Y :=
  (1,X.move w.2 fun i => b w.1 w.2 i - τ • U w.1 w.2 i)

theorem view_velocity (b U : ℝ → Y → ι → V) (τ : ℝ) (i : ι) (w : ℝ × Y) :
    X.view i (X.velocity b U τ w) =
      (1,(X.site w.2 i).2,b w.1 w.2 i - τ • U w.1 w.2 i) :=
  Prod.ext rfl (X.read_move _ _ _)

theorem view_kick (i : ι) (a : V) : X.view i (0,X.kick i a) = (0,0,a) :=
  Prod.ext rfl (X.read_kick i a)

end Coordinates

variable [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {m : Measure Y} [SigmaFinite m] {X : Coordinates ι Y V}
  {p : ℝ → Y → ℝ} {b U : ℝ → Y → ι → V} {T τ t : ℝ}

/-- Weak kinetic equation. It imposes no time differentiability of p. -/
structure KineticLaw (X : Coordinates ι Y V) (m : Measure Y) (p : ℝ → Y → ℝ)
    (b U : ℝ → Y → ι → V) (τ T : ℝ) (B : Boundary Y := .free Y) : Prop where
  path : DensityPath m p T
  drift : ∀ i, Measurable (fun w : ℝ × Y => b w.1 w.2 i)
  measurable : ∀ i, Measurable (fun w : ℝ × Y => U w.1 w.2 i)
  transport : WeakRule m p T (X.velocity b U τ) (fun _ => 0) 1 B
  score : 0 < τ → ∀ i a, WeakRule m p T (fun _ => (0,X.kick i a))
    (fun w => ⟪U w.1 w.2 i,a⟫) 0

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- Test the full compact formulation at a single site. The test need
not decay in the unobserved configuration variables. -/
theorem WeakRule.project {A : ℝ × Y → ℝ × Y} {c : ℝ × Y → ℝ} {r : ℝ}
    (h : WeakRule m p T A c r) (hp : DensityPath m p T) (ht : t ∈ Icc 0 T)
    (i : ι) {φ : Point V → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {C : ℝ} (hb : ∀ s ∈ Icc 0 T, ∀ z, ‖φ (s,z)‖ ≤ C)
    {g : ℝ × Y → ℝ} (hi : Integrable g (flow m p t))
    (he : ∀ w : ℝ × Y, fderiv ℝ φ (X.view i w) (X.view i (A w)) +
        c w * φ (X.view i w) = g w) :
    r * (pairing m p (φ ∘ X.view i) t - pairing m p (φ ∘ X.view i) 0) =
      ∫ w, g w ∂flow m p t := by
  have hu : weakOp A c (φ ∘ X.view i) = g := by
    funext w
    rw [weakOp, ((hφ.differentiable (by simp) _).hasFDerivAt.comp w
      (X.view i).hasFDerivAt).fderiv]
    exact he w
  rw [← hu] at hi ⊢
  exact h.bounded hp ht (hφ.comp (X.view i).contDiff)
    (fun s hs y => hb s hs (X.site y i)) hi

namespace KineticLaw

variable (h : KineticLaw X m p b U τ T)
include h

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem advect (ht : t ∈ Icc 0 T) (i : ι)
    {φ : Point V → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {C : ℝ} (hb : ∀ s ∈ Icc 0 T, ∀ z, ‖φ (s,z)‖ ≤ C)
    {g : ℝ × Y → ℝ} (hi : Integrable g (flow m p t))
    (he : ∀ w : ℝ × Y, fderiv ℝ φ (X.view i w)
      (1,(X.site w.2 i).2,b w.1 w.2 i - τ • U w.1 w.2 i) = g w) :
    pairing m p (φ ∘ X.view i) t - pairing m p (φ ∘ X.view i) 0 = ∫ w, g w ∂flow m p t := by
  simpa only [one_mul] using h.transport.project (X := X) h.path ht i hφ hb hi
    (fun w => by rw [X.view_velocity,zero_mul,add_zero,he])

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem integrate_by_parts (hτ : 0 < τ) (ht : t ∈ Icc 0 T) (i : ι) (a : V)
    {φ : Point V → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {C : ℝ} (hb : ∀ s ∈ Icc 0 T, ∀ z, ‖φ (s,z)‖ ≤ C)
    {g : ℝ × Y → ℝ} (hi : Integrable g (flow m p t))
    (he : ∀ w : ℝ × Y, fderiv ℝ φ (X.view i w) (0,0,a) +
      ⟪U w.1 w.2 i,a⟫ * φ (X.view i w) = g w) :
    (∫ w, g w ∂flow m p t) = 0 := by
  simpa only [zero_mul] using ((h.score hτ i a).project (X := X) h.path ht i hφ hb hi
    (fun w => by rw [X.view_kick,he])).symm

end KineticLaw

end
end JabinWang.JFA
