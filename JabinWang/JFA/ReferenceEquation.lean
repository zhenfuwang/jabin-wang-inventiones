import JabinWang.JFA.InteriorFlux

/-!
# Deriving the interior equation from the weak Vlasov equation

This supplies the last identity needed by the space-time mollifier
construction. The calculation never differentiates the mean field.
-/

namespace JabinWang.JFA
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {μ : Measure (Phase V)} [SigmaFinite μ] [IsLocallyFiniteMeasure μ]
  {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {K : V → V → V} {q : ℝ → Phase V → ℝ} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

namespace VlasovReference
variable (h : VlasovReference μ K e q X S σ T δ θ)
include h

omit [SigmaFinite μ] [IsLocallyFiniteMeasure μ] [FiniteDimensional ℝ V] in
theorem gradient_measurable : Measurable (velocityGradient q S) :=
  h.path.measurable.smul h.score

theorem local_transport (hK : BoundedForce K M) :
    LocallyIntegrable (transportTerm (meanDrift μ Prod.fst K q) X (velocityGradient q S))
      (cylinder μ T) := by
  haveI : IsLocallyFiniteMeasure (cylinder μ T) := by unfold cylinder; infer_instance
  obtain ⟨B,hB,hb⟩ := h.bounded
  let A := max B M
  have hu : B ≤ A := le_max_left _ _
  have hc : Continuous (fun w : Point V => A * ‖w.2.2‖ + A*A) :=
    (continuous_const.mul continuous_snd.snd.norm).add continuous_const
  have hm : Measurable (transportTerm (meanDrift μ Prod.fst K q) X (velocityGradient q S)) :=
    (continuous_inner.measurable.comp (h.space.prodMk measurable_snd.snd)).add
      (continuous_inner.measurable.comp
        (h.gradient_measurable.prodMk (hK.mean_measurable h.path.measurable)))
  refine hc.locallyIntegrable.mono hm.aestronglyMeasurable ?_
  filter_upwards [hb,cylinder_time μ T] with w hw ht
  have ha := (hK.meanDrift_bound (q := q) measurable_fst (h.path.density w.1 ht)).1 w.2
  exact transport_estimate (a := meanDrift μ Prod.fst K q) (X := X) (G := velocityGradient q S)
    (hB.trans hu) (hw.2.1.trans hu) (hw.2.2.trans hu) (ha.trans (le_max_right _ _))

omit [SigmaFinite μ] in
theorem local_component (i : Fin d) :
    LocallyIntegrable (fun u => ⟪e i,velocityGradient q S u⟫) (cylinder μ T) := by
  haveI : IsLocallyFiniteMeasure (cylinder μ T) := by unfold cylinder; infer_instance
  obtain ⟨B,hB,hb⟩ := h.bounded
  have hm : Measurable (fun u => ⟪e i,velocityGradient q S u⟫) :=
    continuous_inner.measurable.comp (measurable_const.prodMk h.gradient_measurable)
  refine (locallyIntegrable_const B).mono hm.aestronglyMeasurable (hb.mono fun u hu => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [e.norm_eq_one,one_mul,Real.norm_of_nonneg hB]
  exact hu.2.2

omit h in
theorem strong (hr : VlasovReference (dx.prod dv) K e q X S σ T δ θ)
    (hK : BoundedForce K M) : StrongVlasov (dx.prod dv) K e q X S σ T := by
  refine ⟨hr.positive,hr.path,hr.space,hr.score,hr.bounded,hr.dx,hr.dv,?_⟩
  intro ψ hd hs hu
  let a := meanDrift (dx.prod dv) Prod.fst K q
  let G := velocityGradient q S
  let A := fun u : Point V => q u.1 u.2 * fderiv ℝ ψ u (1,0,0)
  let R := fun u : Point V => transportTerm a X G u * ψ u
  let B := fun i (u : Point V) => ⟪e i,G u⟫ * fderiv ℝ ψ u (0,0,e i)
  have hi (v : Point V) := (hd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hf : Integrable A (cylinder (dx.prod dv) T) :=
    hr.path.integrable.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (hi _) (hs.fderiv_apply ℝ _)
  have ht : Integrable R (cylinder (dx.prod dv) T) :=
    (hr.local_transport hK).integrable_smul_right_of_hasCompactSupport hd.continuous hs
  have hb i : Integrable (B i) (cylinder (dx.prod dv) T) :=
    (hr.local_component i).integrable_smul_right_of_hasCompactSupport (hi _) (hs.fderiv_apply ℝ _)
  have he := (hr.weak hK).transport.interior hr.path hr.positive.le hd hs hu
  change Vanishes (cylinder (dx.prod dv) T)
    (fun u => q u.1 u.2 * weakOp ((single V).velocity (singleScore a) (singleScore S) σ)
      (fun _ => 0) ψ u) at he
  simp_rw [vlasov_expansion e q X a S σ ψ] at he
  exact interior_identity (σ := σ) (Z := transportDiv q X G a ψ) hf ht hb
    (hr.cancellation hK hd hs) he

end VlasovReference
end
end JabinWang.JFA
