import JabinWang.JFA.KineticLift
import JabinWang.JFA.PositionPower

/-!
# Polynomial distortion of the deterministic inverse shears
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}

variable {D : Translations dx} {B δ' : ℝ} {l : V → V}
    [SigmaFinite dx] [dv.IsAddHaarMeasure]

theorem back_stream_weight (P : PositionPower D) (hk : 0 ≤ k) (hh : 0 < h) (hle : h ≤ 1)
    (z : Phase V) :
    P.weight k ((stream D dv h).back z) ≤ P.weight k z * Real.exp (2*k*h) := by
  have h := P.stream_bound hk hh hle z.1 (-z.2)
  simpa [PositionPower.weight,stream,phasePower,phaseRadius,sub_eq_add_neg] using h

theorem back_kick_weight (P : PositionPower D) (hk : 0 ≤ k) (hh : 0 < h) (hle : h ≤ 1)
    (hp : Density (dx.prod dv) p) (hK : BoundedForce K M)
    (ω : Unit × Fin d → Bool) (z : Phase V) :
    P.weight k ((((vlasov D dv e 0 hK).rule h).kick p hp ω).back z) ≤
      P.weight k z * Real.exp (kickRate k M 0 d * h) := by
  let b := (vlasov D dv e 0 hK).force p z ()
  have hb : ‖-b‖ ≤ M := by rw [norm_neg]; exact (vlasov D dv e 0 hK).bounded p hp z ()
  have hu := kicked_power e hk (le_refl (0 : ℝ)) hh hle (P.proj z.1,z.2)
    (b := fun _ : Unit => -b) () hb
  change phasePower k (P.proj z.1,z.2 - (h • b + amplitude 0 h • noise e ω ())) ≤ _
  simpa [PositionPower.weight,kicked,increment,amplitude,sub_eq_add_neg] using hu

variable {dx₀ : Measure V} [dx₀.IsAddHaarMeasure] (hm : dx.prod dv ≪ dx₀.prod dv)
    (hp : Profile D dv L A p)
include hp hm

theorem stream_energy (he : EnergyBound (dx.prod dv) p δ θ) (hh : 0 ≤ h)
    (hd : 0 < δ') (hb : δ' * Real.exp h ≤ δ) :
    EnergyBound (dx.prod dv) ((stream D dv h).push p) δ' θ := by
  have hu := advance_energy (J := Unit) (S := fun _ => stream D dv h)
    (fun _ => streamLift D dx₀ dv hh) hp hm he hd hb
  have heq : advance (fun _ : Unit → Bool => stream D dv h) p = (stream D dv h).push p :=
    funext fun _ => Fintype.expect_const _
  rwa [heq] at hu

theorem stream_relative (P : PositionPower D) (hk : 0 ≤ k) (hh : 0 < h) (hle : h ≤ 1)
    (hr : RelativeBound (dx.prod dv) p (P.weight k) B) (hb : 0 ≤ B) :
    RelativeBound (dx.prod dv) ((stream D dv h).push p) (P.weight k)
      (B * Real.exp (2*k*h) * Real.exp h) := by
  have hu := advance_relative (J := Unit) (S := fun _ => stream D dv h)
    (fun _ => streamLift D dx₀ dv hh.le) hp hm hr hb
    (fun _ => back_stream_weight P hk hh hle)
  have heq : advance (fun _ : Unit → Bool => stream D dv h) p = (stream D dv h).push p :=
    funext fun _ => Fintype.expect_const _
  rwa [heq] at hu


end
end JabinWang.JFA.Split
