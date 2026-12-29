import JabinWang.JFA.CubeDirections

/-!
# The Liouville and nonlinear Vlasov difference schemes

The force is sampled at the beginning of the step. The velocity map
is a translation on each position fiber. Only the Vlasov rule needs
the previous density to evaluate the force.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {ι Y V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {m : Measure Y} {X : Coordinates ι Y V} {d N : ℕ} {M τ : ℝ}
    {dx dv : Measure V} {K : V → V → V}

structure Scheme (X : Coordinates ι Y V) (m : Measure Y)
    (e : OrthonormalBasis (Fin d) ℝ V) (M τ : ℝ) where
  frame : CanonicalFrame X
  force : (Y → ℝ) → Y → ι → V
  bounded : ∀ p, Density m p → ∀ y i, ‖force p y i‖ ≤ M
  measurable : ∀ p, Density m p → ∀ i, Measurable fun y => force p y i
  rule : ℝ → Rule m (ι × Fin d)
  shift : ∀ h p hp ω y, ((rule h).kick p hp ω).fwd y =
    y + vector X (increment e h (amplitude τ h) (force p y) ω)

namespace Scheme
variable {e : OrthonormalBasis (Fin d) ℝ V} (A : Scheme X m e M τ)
    {p : Y → ℝ} (hp : Density m p)

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem forward (h : ℝ) (n : ℕ) (ω : ι × Fin d → Bool) (y : Y) :
    ((A.rule h).shifts hp n ω).fwd y =
      y + (h • vector X (A.force ((A.rule h).pre hp n) y) +
        amplitude τ h • vector X (noise e ω)) := by
  rw [Rule.shifts,A.shift,vector_increment e A.frame]

def drift (p : ℝ → Y → ℝ) (s : ℝ) := A.force (p s)

end Scheme

variable (D : Translations dx) (dv : Measure V) [SigmaFinite dx] [dv.IsAddHaarMeasure]
    (e : OrthonormalBasis (Fin d) ℝ V) (τ : ℝ)

def liouville (hn : 0 < N) (hK : BoundedForce K M) :
    Scheme (particles N V) (iid (dx.prod dv) N) e M τ where
  frame := frame_particles N V
  force _ := particleDrift Prod.fst K N 0
  bounded _ _ y i := hK.particleDrift_le _ hn _ y i
  measurable _ _ i := hK.particleDrift_measurable measurable_fst _ i
  rule h := {
    stream := streamN D dv h N
    kick := fun _ _ ω =>
      accelerateN dx dv (fun x => increment e h (amplitude τ h) (particleDrift id K N 0 x) ω)
        (measurable_pi_lambda _ fun i =>
          (measurable_const.smul (hK.particleDrift_measurable measurable_id 0 i)).add
            measurable_const) }
  shift := by
    intro h p hp ω y
    funext i
    rw [Pi.add_apply,vector_particles]
    exact Prod.ext (add_zero _).symm rfl

def vlasov (hK : BoundedForce K M) :
    Scheme (single V) (dx.prod dv) e M τ where
  frame := frame_single V
  force p z _ := field (lawOfDensity (dx.prod dv) p) Prod.fst K z.1
  bounded p hp z _ :=
    (hK.meanDrift_bound measurable_fst (q := fun _ => p) (s := 0) hp).1 z
  measurable p hp _ :=
    (hK.meanDrift_bound measurable_fst (q := fun _ => p) (s := 0) hp).2
  rule h := {
    stream := stream D dv h
    kick := fun p hp ω => by
      letI := hp.probability
      exact accelerate dx dv (fun x => h • field (lawOfDensity (dx.prod dv) p) Prod.fst K x +
        amplitude τ h • noise e ω ())
        ((measurable_const.smul (hK.field_measurable measurable_fst)).add measurable_const) }
  shift := by
    intro h p hp ω y
    rw [vector_single]
    exact Prod.ext (add_zero _).symm rfl

end
end JabinWang.JFA.Split
