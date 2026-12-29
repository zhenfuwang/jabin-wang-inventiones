import JabinWang.JFA.ProfileGeometry

/-!
# The Vlasov equation from uniform bounds on the spatial profiles

The local regularity argument only needs to supply the two sets of
spatial bounds. No initial moment, entropy or time modulus is used.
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
variable {D : Translations dx} {B : Boundary (Phase V)}
    [SigmaFinite dx] [dv.IsAddHaarMeasure]

theorem compact_vlasov [IsLocallyFiniteMeasure dx] (P : PositionPower D)
    (hK : BoundedForce K M) (hp : Density (dx.prod dv) p) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hi : B.Interior (dx.prod dv)) (hw : Determines (dx.prod dv) D.reducePhase)
    (hs : Streaming (single V) B (vlasov D dv e τ hK).rule)
    (hr : ∀ n t, t ∈ Icc 0 T →
      Regular (dx.prod dv) D.reducePhase L A (incoming (vlasov D dv e τ hK).rule hp n t) ∧
      Regular (dx.prod dv) D.reducePhase L A (outgoing (vlasov D dv e τ hK).rule hp n t)) :
    ∃ q, StrongPath (dx.prod dv) (vlasov D dv e τ hK).rule hp D.reducePhase L A q T ∧
      KineticPDE (single V) (dx.prod dv) e q
        (singleScore (meanDrift (dx.prod dv) Prod.fst K q)) τ T B := by
  have ht := P.tight e hK hτ hp T
  obtain ⟨q,hq⟩ := strong_path hi hw hT ((vlasov D dv e τ hK).trace hp hs hτ hT)
    (L := L) (A := A) ⟨fun n t h => (hr n t h).1,ht.1⟩ ⟨fun n t h => (hr n t h).2,ht.2⟩
  exact ⟨q,hq,mean_equation hK hτ hT hs hq⟩


end
end JabinWang.JFA.Split
