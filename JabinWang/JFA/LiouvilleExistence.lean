import JabinWang.JFA.KineticLimit
import JabinWang.JFA.KineticStreaming
import JabinWang.JFA.LiouvilleSlices
import JabinWang.JFA.WeakData
import JabinWang.JFA.ExchangeStep

/-!
# Global existence for the Liouville equation with a bounded measurable force

One choice of the density and weak score works on every time interval.
The moment order is any strictly positive real number. The construction
also gives the entropy bound at every time for the chosen traces
and preserves exchangeability of the initial density.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ k : ℝ} {K : V → V → V} {p : (Fin N → Phase V) → ℝ}

structure LiouvilleSolution (μ : Measure (Phase V)) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V) {N : ℕ} (p : (Fin N → Phase V) → ℝ)
    (q : ℝ → (Fin N → Phase V) → ℝ) (U : ℝ → (Fin N → Phase V) → Fin N → V)
    (τ k : ℝ) (B : Boundary (Fin N → Phase V) := .free _) : Prop where
  initial : q 0 = p
  data : ∀ T, 0 ≤ T → WeakData (particles N V) (iid μ N) e q
    (particleDrift Prod.fst K N) U τ T B
  continuous : ∀ T, 0 ≤ T → Split.weakContinuous (iid μ N) q T
  entropy : ∀ t, 0 ≤ t → DissipatesAt (iid μ N) q U τ t
  moment : ∀ T, 0 ≤ T → ∃ D : ℝ, ∀ t ∈ Icc 0 T,
    Integrable (particleMoment k) (laws (iid μ N) q t) ∧
    (∫ y, particleMoment k y ∂laws (iid μ N) q t) ≤ D
  symmetry : ExchangeableDensity μ p → ∀ t, 0 ≤ t → ExchangeableDensity μ (q t)

namespace Split
variable {dx dv : Measure V} [SigmaFinite dx] [dv.IsAddHaarMeasure]
    {D : Translations dx} {B : Boundary (Fin N → Phase V)}
    (e : OrthonormalBasis (Fin d) ℝ V)

theorem fixed_drift (D : Translations dx) (hK : BoundedForce K M) (hn : 0 < N)
    (hp : Density (iid (dx.prod dv) N) p) (τ T : ℝ) :
    DriftLimit (liouville D dv e τ hn hK) hp (particleDrift Prod.fst K N) T where
  measurable i := (hK.particleDrift_measurable measurable_fst 0 i).comp measurable_snd
  bound t _ y i := hK.particleDrift_le _ hn t y i
  limit := ⟨fun _ => 0,tendsto_const_nhds,fun _ _ _ _ _ => by
    change ‖particleDrift _ _ _ 0 _ _ - _‖ ≤ 0
    simp [particleDrift]⟩

theorem liouville_exists (P : PositionPower D) (hK : BoundedForce K M)
    (hn : 0 < N) (hτ : 0 ≤ τ) (hk : 0 < k)
    (hp : Density (iid (dx.prod dv) N) p) (hf : Integrable (boltz p) (iid (dx.prod dv) N))
    (hi : Integrable (particleMoment k) (lawOfDensity (iid (dx.prod dv) N) p))
    {m₀ : Measure (Fin N → Phase V)} [m₀.IsAddHaarMeasure]
    (hm : iid (dx.prod dv) N ≤ m₀) (hb : B.Interior (iid (dx.prod dv) N))
    (hs : Streaming (particles N V) B (liouville D dv e τ hn hK).rule) :
    ∃ q U, LiouvilleSolution (dx.prod dv) K e p q U τ k B := by
  let A := liouville D dv e τ hn hK
  obtain ⟨G,hu⟩ := liouville_slices P e hK hn hτ hk hp hf hi hm
  have s : ∀ T, 0 ≤ T → ∃ L, SliceControl G A.rule hp L T := fun T _ => hu T
  obtain ⟨q,hq⟩ := compact_path hb s (fun _ hT => A.trace hp hs hτ hT)
  obtain ⟨w,hw⟩ := global_current s hτ hq
  refine ⟨q,score e q w,(hq 0 le_rfl).initial,?_,fun T hT => (hq T hT).continuous,?_,?_,?_⟩
  · intro T hT
    obtain ⟨L,hL⟩ := hu T
    refine ⟨(hq T hT).path,A.flux_score hL (hw T hT) (hq T hT),
      A.equation hs hτ (fixed_drift e D hK hn hp τ T) (hq T hT) ?_,
      score_entropy_path e hL hτ hT hw (hq T hT)⟩
    intro t ht
    exact ⟨(hq t ht.1).cylinder_left (hL.restrict ht.2),
      (hq t ht.1).cylinder_right (hL.restrict ht.2) hτ ht.1⟩
  · intro t ht
    obtain ⟨L,hL⟩ := hu t
    exact score_dissipates e (hw t ht) (hq t ht) hL hτ ht
  · intro T hT
    obtain ⟨L,hL⟩ := P.uniform e hn hK hτ hk.le hp hi T
    refine ⟨L,fun t ht => ?_⟩
    have hd := (hq T hT).path.density t ht
    have hz := moment_limit hd (fun n => ((before_path A.rule hp T n).density t ht))
      ((hq T hT).pre ht) (particleMoment_measurable N hk.le) (particleMoment_nonneg k)
      (B := L) (fun n => (hL _ (mesh_pos n) (mesh_le n) t ht).1)
    rw [laws,hd.integral]
    exact ⟨(hd.weighted _).mpr hz.integrable,hz.bound⟩
  · exact fun hx t ht => exchangeable_path (hq t ht) hx (right_mem_Icc.mpr ht)

end Split
end
end JabinWang.JFA
