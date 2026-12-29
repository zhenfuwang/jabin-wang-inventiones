import JabinWang.JFA.TorusTrace

/-!
# The strong Vlasov equation for periodic lifts

The convolution uses the mass of one cell, while the interior equation
can be tested anywhere in the covering space. Replacement of the density
on a null set in every time slice preserves both facts.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

structure Strong (C : TorusCell V) (dx dv : Measure V) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V) (q : ℝ → Phase V → ℝ)
    (X : Point V → V) (S : ℝ → Phase V → V) (σ T δ θ : ℝ) : Prop
    extends C.Sobolev dx dv q X S T where
  diffusion : 0 ≤ σ
  exponential : ScoreBound (C.phase dx dv) q S δ θ T
  continuity : TestContinuity (dx.prod dv) q T
  equation : KineticEquation (cylinder (dx.prod dv) T) e (Function.uncurry q)
    (transportTerm (meanDrift (C.phase dx dv) Prod.fst K q) X (velocityGradient q S))
    (velocityGradient q S) σ T

namespace Strong
variable (h : C.Strong dx dv K e q X S σ T δ θ)
include h

theorem representative :
    ∃ r, C.Strong dx dv K e r X S σ T δ θ ∧ Continuous (Function.uncurry r) ∧
      ∀ t ∈ Icc 0 T, r t =ᵐ[C.phase dx dv] q t := by
  obtain ⟨r,hr,hper,hn,he⟩ := h.continuous_version h.continuity
  have hc (t) (ht : t ∈ Icc 0 T) : r t =ᵐ[C.phase dx dv] q t := (C.phase_ac dx dv).ae_le (he t ht)
  have hp := h.path.replace hr.measurable (fun t _ => hn t) hc
  have ht := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0 : ℝ)) (b := T))
  have he' := ht.mono fun s hs => (he s hs).symm
  have hcell : ∀ᵐ s ∂volume.restrict (Icc 0 T), q s =ᵐ[C.phase dx dv] r s :=
    ht.mono fun s hs => (hc s hs).symm
  have hu := cylinder_congr h.path.measurable hp.measurable he'
  have hg : velocityGradient q S =ᵐ[cylinder (dx.prod dv) T] velocityGradient r S :=
    hu.mono fun _ hh => congrArg (· • _) hh
  refine ⟨r,⟨⟨h.positive,hp,h.space,h.score,hper,h.periodicX,h.periodicS,?_,?_,?_,?_⟩,
    h.diffusion,h.exponential.replace hcell,?_,h.equation.congr hu ?_ hg⟩,hr,hc⟩
  · obtain ⟨B,hB,hb⟩ := h.mass
    refine ⟨B,hB,?_⟩
    filter_upwards [hb,hcell] with s hs hs'
    have hG : (fun z => velocityGradient q S (s,z)) =ᵐ[C.phase dx dv]
        (fun z => velocityGradient r S (s,z)) := hs'.mono fun _ hh => congrArg (· • _) hh
    exact ⟨hs.1,hs.2.1.congr hG,by rw [← integral_congr_ae (hG.mono fun _ hh => congrArg norm hh)]; exact hs.2.2⟩
  · obtain ⟨B,hB,hb⟩ := h.bounded
    refine ⟨B,hB,?_⟩
    filter_upwards [hb,hu,hg] with w hw hq hG
    change q w.1 w.2 = r w.1 w.2 at hq
    rwa [← hq,← hG]
  · filter_upwards [he',h.dxWeak] with s hs hx
    exact fun v => partial_congr (hx v) hs (ae_eq_refl _)
  · filter_upwards [he',h.dvWeak] with s hs hv
    exact fun v => partial_congr (hv v) hs (hs.mono fun _ hh => congrArg (· * _) hh)
  · intro ψ hd hs
    refine (h.continuity ψ hd hs).congr fun s hst => ?_
    rw [laws_eq (he s hst)]
  · have heq : ∀ᵐ u ∂cylinder (dx.prod dv) T,
        laws (C.phase dx dv) q u.1 = laws (C.phase dx dv) r u.1 :=
      Measure.quasiMeasurePreserving_fst.ae (hcell.mono fun _ hs => laws_eq hs)
    filter_upwards [heq,hg] with w hw hG
    rw [transportTerm,transportTerm,meanDrift,meanDrift,hw,hG]

theorem distributional (hK : BoundedForce K M) (hc : ContinuousTrace q T) :
    ∃ B, DistributionalData (dx.prod dv) e (meanDrift (C.phase dx dv) Prod.fst K q)
      (Function.uncurry q) X (velocityGradient q S) σ T B := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  have hu := hc.bound h.positive (hb.mono fun _ hw => hw.1)
  refine ⟨max B M,h.positive,hB.trans (le_max_left _ _),h.path.measurable,h.space,
    h.path.measurable.smul h.score,hK.mean_measurable h.path.measurable,?_,?_,
    hb.mono fun _ hw => hw.2.1.trans (le_max_left _ _),
    hb.mono fun _ hw => hw.2.2.trans (le_max_left _ _),?_,h.dxWeak,?_,h.equation⟩
  · exact (cylinder_time (dx.prod dv) T).mono fun w hw => (h.path.density _ hw).nonneg w.2
  · intro w hw
    change ‖q w.1 w.2‖ ≤ _
    rw [Real.norm_of_nonneg ((h.path.density _ hw).nonneg _)]
    exact (hu _ hw _).trans (le_max_left _ _)
  · intro s hs z
    exact ((hK.meanDrift_bound (q := q) measurable_fst
      (h.path.density s hs)).1 z).trans (le_max_right _ _)
  · filter_upwards [h.dvWeak] with s hs
    intro v
    simpa only [velocityGradient,real_inner_smul_left,Function.uncurry_apply_pair] using hs v

end Strong

end
end JabinWang.JFA.TorusCell
