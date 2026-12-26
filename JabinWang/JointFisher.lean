import JabinWang.JointGradient

/-!
# Recovering the time-integrated weak gradient from joint tests

The spatial test on a slice may be chosen after the time has been
fixed. Test it with the restriction of a smooth one-particle function.
The mass and Fisher bounds ensure absolute integrability of both sides,
so Fubini gives the weak identity on each good initial time interval.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The unweighted Fisher data on an initial interval, including the
convention that the density gradient vanishes on the vacuum. -/
structure FisherData (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (s : ℝ) : Prop where
  measurable : ∀ i, AEStronglyMeasurable (w i)
    ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))
  vacuum : ∀ i, ∀ᵐ z ∂(volume.restrict (Ioc 0 s)).prod
    (Measure.pi fun _ : Fin N => torusVolume d), ρ z.1 z.2 = 0 → w i z = 0
  fisher : ∀ i, Integrable (fun z => ‖w i z‖ ^ 2 / ρ z.1 z.2)
    ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))

variable [InnerProductSpace ℝ E] {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E} {s t : ℝ}

/-- A coordinate of the gradient is dominated by the density plus the
Fisher integrand, with the zero case supplied by the vacuum condition. -/
theorem FisherData.integrable_inner (h : FisherData ρ w s)
    (hp : ∀ q x, 0 ≤ ρ q x) (he : Orthonormal ℝ e)
    (hr : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d)))
    (i : Fin N) (j : Fin d) :
    Integrable (fun z => ⟪w i z, e j⟫)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d)) := by
  refine (hr.add (h.fisher i)).mono' ((h.measurable i).inner aestronglyMeasurable_const) ?_
  filter_upwards [h.vacuum i] with z hz
  refine (norm_inner_le_norm _ _).trans ?_
  rw [he.norm_eq_one, mul_one]
  change ‖w i z‖ ≤ ρ z.1 z.2 + ‖w i z‖ ^ 2 / ρ z.1 z.2
  rcases (hp z.1 z.2).eq_or_lt with heq | hpos
  · simp [hz heq.symm, heq.symm]
  · rw [← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith only [sq_nonneg (‖w i z‖ - ρ z.1 z.2), mul_nonneg (norm_nonneg (w i z)) hpos.le]

/-- Joint spatial gradient testing implies the integrated gradient
identity for every smooth periodic space-time test of one particle. -/
theorem FisherData.gradient (hs : FisherData ρ w s) (hst : s ∈ Icc 0 t)
    (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (he : Orthonormal ℝ e)
    (hj : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    FisherGradient ρ w e s := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := (volume.restrict (Ioc 0 s)).prod m
  have hsub : Ioc 0 s ⊆ Icc 0 t := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hst.2)
  have hr : Integrable (Function.uncurry ρ) μ := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      exact integrable_of_integral_eq_one (hmass q (hsub hq))
    · refine (integrable_const (1 : ℝ)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      simpa only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hp _ _)] using
        (hmass q (hsub hq)).symm
  refine ⟨hs.measurable, hs.vacuum, hs.fisher, ?_⟩
  intro i j φ hd hper
  have hπ : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have ht : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ hq =>
      hsub hq)
  have hb (ψ : ℝ × Cell d → ℝ) (hc : Continuous ψ) (hψ : SpacePeriodic ψ) :
      MemLp (fun z => ψ (timePosition i z)) ⊤ μ := by
    obtain ⟨B, hB⟩ := hψ.boundedOn hc t
    exact memLp_top_of_bound (hc.measurable.comp hπ).aestronglyMeasurable B
      (ht.mono fun z hz => hB (timePosition i z) hz)
  have hl : Integrable (fun z => ρ z.1 z.2 * spacePartial j φ (timePosition i z)) μ :=
    hr.mul_of_top_left (hb _ ((hd.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hper.partial j))
  have hu : Integrable (fun z => ⟪w i z, e j⟫ * φ (timePosition i z)) μ :=
    (hs.integrable_inner hp he hr i j).mul_of_top_left (hb _ hd.continuous hper)
  rw [integral_prod _ hl, integral_prod _ hu, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hj] with q hq
  have hslice : PeriodicTest (fun x => φ (q, x)) := by
    refine ⟨hd.comp (contDiff_const.prodMk contDiff_id), fun a x => ?_⟩
    simpa using hper a (q, x)
  have hder (x : Fin N → Cell d) :
      fderiv ℝ (fun y : Fin N → Cell d => φ (q, y i)) x (Pi.single i (Pi.single j 1)) =
        spacePartial j φ (q, x i) := by
    have hd' := ((hd.differentiable (by simp) (q, x i)).hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) q x).prodMk (hasFDerivAt_apply (𝕜 := ℝ) i x))).fderiv
    rw [show fderiv ℝ (fun y : Fin N → Cell d => φ (q, y i)) x = _ from hd']
    simp [spacePartial, spaceAxis]
  simpa only [hder, timePosition] using hq i j _ (hslice.configuration i)

theorem fisherGradient_of_joint (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (he : Orthonormal ℝ e)
    (hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s)
    (hj : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherGradient ρ w e s := by
  filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with s hs hst
  exact hs.gradient hst hm hp hmass he hj

end JabinWang
