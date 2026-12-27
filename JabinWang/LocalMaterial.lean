import JabinWang.PrefixDistribution
import JabinWang.ClosedLogRate

/-!
# One extension of the logarithmic test for all shorter intervals

The extension is made on the whole time slab, using the material
equation there. Only the weak particle tests are localized in time.
Their integrated identities then hold almost everywhere on the slab.
-/

namespace JabinWang
open MeasureTheory Set Filter InteractionFields
open scoped Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t s σ σN K D c G A : ℝ} {b : Cell d → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem ReferenceSlab.restrict (h : ReferenceSlab r P R t) (hs : s ≤ t) :
    ReferenceSlab r P R s := by
  have hi : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs
  exact ⟨h.continuous.mono (prod_mono hi Subset.rfl), h.measurable, fun _ hq => h.periodic _ (hi hq),
    h.grad, h.hess, fun _ hq => h.hess_periodic _ (hi hq), h.time,
    ae_restrict_of_ae_restrict_of_subset hi h.spatial⟩

theorem SlabEquation.restrict (h : SlabEquation r P R e σ t) (hs : s ≤ t) :
    SlabEquation r P R e σ s := by
  have hl : (volume.restrict (Icc 0 s)).prod (volume : Measure (Cell d)) ≤
      (volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono (prod_mono (Icc_subset_Icc_right hs) Subset.rfl) le_rfl
  obtain ⟨B, hB⟩ := h.bounded
  exact ⟨h.trace.filter_mono (ae_mono hl), h.equation.filter_mono (ae_mono hl),
    B, hB.filter_mono (ae_mono hl)⟩

omit [InnerProductSpace ℝ E] in
theorem DriftEnvelope.restrict (h : DriftEnvelope ρ R t b) (hs : s ≤ t) :
    DriftEnvelope ρ R s b := by
  have hi : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs
  exact ⟨h.measurable, h.local_bound, ae_restrict_of_ae_restrict_of_subset hi h.bound,
    ae_restrict_of_ae_restrict_of_subset hi h.particle⟩

/-- Material steps can use different approximating tests at different
times. Their limiting action has the same coefficients throughout. -/
theorem local_material_steps (ht : 0 < t) (hσN : 0 < σN) (hD : 0 ≤ D)
    (hv : TraceReference r t c) (he : Orthonormal ℝ e)
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (hpow : HessianPower P t A)
    (hscore : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointScore (particleSlice ρ s) u e)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : ∀ s ∈ Ioo 0 t, EntropySolutionOnTests (torusVolume d) ρ u σN s (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hslab : ReferenceSlab r P R t) (htime : ReferenceTimeEquation r R.dt t)
    (heq : SlabEquation r P (materialEquation P e R) e σ t)
    (hkernel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ r u e P (materialEquation P e R) s (δ s))
    (hd : StronglyMeasurable (Function.uncurry R.drift))
    (hi : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume))
    (henv : DriftEnvelope ρ R t b) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∃ T,
      WeakLiouvilleStep (torusVolume d) ρ r u e P (materialEquation P e R) T σ σN s (δ s) := by
  obtain ⟨H, hH, r', P', R', p, hreg, hr', hP', hdt, hv'⟩ := hslab.extendPower ht he hv.positive
    (fun s hs => (hv.density s hs).1) (fun s hs => (hP s hs).gradient_bound)
    hpow heq htime hd hi henv.bound
  apply ae_Icc_of_interior
  intro s hs
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2.le
  have h := hsol s hs
  suffices hevo : MaterialEvolution ρ r u e P R δ σ σN s by
    obtain ⟨T, hT⟩ := hevo.steps
    exact hT.mono fun _ hstep => ⟨T, hstep⟩
  refine material_evolution_of_extension hs.1 hσN hD hv.positive he
    (fun _ hq => hv.density _ (hsub hq)) (fun _ hq => hP _ (hsub hq))
    (fun _ hq => hdiv _ (hsub hq)) h (hslab.restrict hs.2.le) (heq.restrict hs.2.le)
    (ae_restrict_of_ae_restrict_of_subset hsub hkernel) hd (henv.restrict hs.2.le)
    hreg (hr'.mono hsub) (hP'.mono hsub) (hdt.mono hsub) hv' ?_
  intro a ha hat
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.particle] with q hq hq'
  have hm := fun v hv => h.mass v (Icc_subset_Icc_right hq.2 hv)
  haveI := particleLaw_finite h.measurable h.nonneg hm
  intro i
  exact hH.approximable (e := e) ha hat hq.1 h.measurable h.nonneg hm i
    ((hq' i).integrable (by norm_num))
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right (hsub hq).2) hscore)

end JabinWang
