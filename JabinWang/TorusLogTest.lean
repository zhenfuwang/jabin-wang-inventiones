import JabinWang.TorusTests

/-!
# Weighted logarithmic tests on the torus

A common smoothing scale regularizes the scalar logarithm, its weak time
derivative, its weak spatial gradient and its weak spatial Hessian. We use
boundedness for the test and its gradient. The time derivative and Hessian
can instead have integrable envelopes under the time-position marginals.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single integrable majorant for the smoothed field under a particle marginal. -/
def SmoothingEnvelope (μ : Measure (ℝ × Cell d)) (a : ℝ × Cell d → ℝ) : Prop :=
  ∃ b, MemLp b 1 μ ∧ ∀ n, ∀ᵐ z ∂μ, ‖smoothSeq (cellTimeVolume d) a n z‖ ≤ b z

theorem SmoothingEnvelope.of_bound {μ : Measure (ℝ × Cell d)} [IsFiniteMeasure μ]
    {a : ℝ × Cell d → ℝ} {C : ℝ} (h : ∀ z, ‖a z‖ ≤ C) : SmoothingEnvelope μ a :=
  ⟨_, memLp_const C, fun n => ae_of_all _ (smoothSeq_bound h n)⟩

theorem SmoothingEnvelope.mono {μ ν : Measure (ℝ × Cell d)} {a : ℝ × Cell d → ℝ}
    (h : SmoothingEnvelope μ a) (hν : ν ≤ μ) : SmoothingEnvelope ν a := by
  obtain ⟨b, hb, hm⟩ := h
  exact ⟨b, hb.mono_measure hν, fun n => ae_mono hν (hm n)⟩

/-- The time restriction is outside the weight, so the same envelopes
work on every shorter interval. -/
theorem particleLaw_mono {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (ρ : ℝ → Y → ℝ) {s t : ℝ} (hst : s ≤ t) :
    particleLaw ν ρ s ≤ particleLaw ν ρ t := by
  simp only [particleLaw, Measure.restrict_prod_eq_prod_univ,
    ← restrict_withDensity (measurableSet_Ioc.prod MeasurableSet.univ)]
  exact Measure.restrict_mono (prod_mono (Ioc_subset_Ioc_right hst) (Subset.refl _)) le_rfl

/-- Scalar components of the logarithmic gradient on the periodic lift. -/
noncomputable def logComponent (r : ℝ → Cell d → ℝ) (P : ℝ → InteractionFields (Cell d) d)
    (j : Fin d) (z : ℝ × Cell d) : ℝ :=
  (P z.1).grad j z.2 / r z.1 z.2

/-- A regular extension of the log reference density across the time interval.
All distributional derivatives are taken on the Euclidean cover. -/
structure TorusLogRegularity (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (e : Fin d → E) (R : ReferenceEquation (Cell d) E)
    (t : ℝ) : Prop where
  derivatives : PeriodicDerivatives (fun z => Real.log (r z.1 z.2))
    (ParticleTest.logData r P e R).dt (logComponent r P) (ParticleTest.logData r P e R).hessian
  bounded : ∃ C, ∀ z : ℝ × Cell d, ‖Real.log (r z.1 z.2)‖ ≤ C
  gradient : ∃ B, ∀ j z, ‖logComponent r P j z‖ ≤ B
  envelopes : ∀ i : Fin N,
    let μ := (particleLaw (Measure.pi fun _ => torusVolume d) ρ t).map (timePosition i)
    SmoothingEnvelope μ (ParticleTest.logData r P e R).dt ∧
      ∀ k, SmoothingEnvelope μ ((ParticleTest.logData r P e R).hessian k)

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {P : ℝ → InteractionFields (Cell d) d} {e : Fin d → E} {R : ReferenceEquation (Cell d) E}
  {s t : ℝ}

/-- The sequence of smooth logarithmic tests is independent of the endpoint. -/
noncomputable def torusLogSequence (N : ℕ) (r : ℝ → Cell d → ℝ) (e : Fin d → E) (n : ℕ) :
    TestData (Fin N → Cell d) E N :=
  (classicalTest e (smoothSeq (cellTimeVolume d) (fun z => Real.log (r z.1 z.2)) n)).lift N

/-- Weighted convergence of the unbounded derivatives at one endpoint.
The same mollifier is used for the logarithm and all its derivatives. -/
def LogDerivativeLimits (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (e : Fin d → E) (R : ReferenceEquation (Cell d) E)
    (s : ℝ) : Prop :=
  ∀ i : Fin N,
    let μ := (particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i)
    let approx := fun a => LpApproximation μ 1 (smoothSeq (cellTimeVolume d) a) a
    approx (ParticleTest.logData r P e R).dt ∧
      ∀ k, approx ((ParticleTest.logData r P e R).hessian k)

/-- The trace and gradient estimates are independent of the method
used to control the time derivative and the Hessian. -/
theorem torus_closure_of_limits
    (hd : PeriodicDerivatives (fun z => Real.log (r z.1 z.2))
      (ParticleTest.logData r P e R).dt (logComponent r P) (ParticleTest.logData r P e R).hessian)
    (hbounded : ∃ C, ∀ z : ℝ × Cell d, ‖Real.log (r z.1 z.2)‖ ≤ C)
    (hgradient : ∃ B, ∀ j z, ‖logComponent r P j z‖ ≤ B)
    (hlimits : LogDerivativeLimits ρ r P e R s)
    {T : LiouvilleTests (Cell d) E N d}
    (hadm : ∀ n, T.admissible (torusLogSequence N r e n))
    (hblock : T.hessian = (torusTests N e).hessian)
    (he : Orthonormal ℝ e) (hs : s ∈ Icc 0 t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂(Measure.pi fun _ => torusVolume d)) = 1)
    (hr : ∀ q ∈ Icc 0 t, ∀ x, 0 < r q x) :
    LogTestClosure (torusVolume d) ρ r P e R T s := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let f := fun z : ℝ × Cell d => Real.log (r z.1 z.2)
  let S := fun n => classicalTest e (smoothSeq (cellTimeVolume d) f n)
  have ht : ({0, s} : Set ℝ) ⊆ Icc 0 t := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨left_mem_Icc.mpr (hs.1.trans hs.2), hs⟩
  refine LogTestClosure.of_marginals S (fun q _ => ⟨hm.of_uncurry_left, hp q⟩)
    (fun q hq => hr q (ht hq)) hadm
    (fun n i k => by rw [hblock]; exact torusTests_hessian he _ i k) ?_ ?_
  · intro q hq i
    obtain ⟨C, hb⟩ := hbounded
    haveI : IsProbabilityMeasure (m.withDensity (fun x => ENNReal.ofReal (ρ q x))) :=
      isProbabilityMeasure_withDensity_of_mass (hp q) (hmass q (ht hq))
    exact smoothSeq_trace (μ := cellTimeVolume d) (ι := fun x => (q, x))
      (continuous_const.prodMk continuous_id) hd.continuous hb
  · intro i
    let μ := (particleLaw m ρ s).map (timePosition i)
    haveI : IsFiniteMeasure (particleLaw m ρ s) :=
      particleLaw_finite hm hp (fun q hq => hmass q (Icc_subset_Icc_right hs.2 hq))
    have hac : μ ≪ cellTimeVolume d := timePosition_ac ρ s i
    refine ⟨?_, ?_, ?_⟩
    · simp only [S, f, hd.time_eq]
      exact (hlimits i).1
    · obtain ⟨B, hb⟩ := hgradient
      simp only [S, f, hd.grad_eq]
      exact LpApproximation.sum_smul (g := fun j => smoothSeq (cellTimeVolume d) (logComponent r P j))
        (f := logComponent r P) e (fun j => smoothSeq_lp_bounded hac (by norm_num) (by norm_num)
          (hd.grad_integrable j) (hb j))
    · intro k
      simp only [S, f, hd.hessian_eq]
      exact (hlimits i).2 k

/-- Closure for any restriction of the test class containing this sequence. -/
theorem TorusLogRegularity.closure_for (h : TorusLogRegularity ρ r P e R t)
    {T : LiouvilleTests (Cell d) E N d}
    (hadm : ∀ n, T.admissible (torusLogSequence N r e n))
    (hblock : T.hessian = (torusTests N e).hessian)
    (he : Orthonormal ℝ e) (hs : s ∈ Icc 0 t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂(Measure.pi fun _ => torusVolume d)) = 1)
    (hr : ∀ q ∈ Icc 0 t, ∀ x, 0 < r q x) :
    LogTestClosure (torusVolume d) ρ r P e R T s := by
  refine torus_closure_of_limits h.derivatives h.bounded h.gradient ?_
    hadm hblock he hs hm hp hmass hr
  intro i
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := (particleLaw m ρ s).map (timePosition i)
  have hac : μ ≪ cellTimeVolume d := timePosition_ac ρ s i
  have hle : μ ≤ (particleLaw m ρ t).map (timePosition i) :=
    Measure.map_mono (particleLaw_mono m ρ hs.2)
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have henv := h.envelopes i
  constructor
  · obtain ⟨b, hb, hbound⟩ := henv.1.mono hle
    exact smoothSeq_lp hac one_ne_zero ENNReal.one_ne_top h.derivatives.time_integrable hb hbound
  · intro k
    obtain ⟨b, hb, hbound⟩ := (henv.2 k).mono hle
    exact smoothSeq_lp hac one_ne_zero ENNReal.one_ne_top (h.derivatives.hess_integrable k) hb hbound

/-- The logarithmic product belongs to the weighted closure of smooth
periodic tests. The time derivatives and Hessians converge in L¹ and
the gradients in L², with separate convergence at both endpoint traces. -/
theorem TorusLogRegularity.closure (h : TorusLogRegularity ρ r P e R t)
    (he : Orthonormal ℝ e) (hs : s ∈ Icc 0 t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂(Measure.pi fun _ => torusVolume d)) = 1)
    (hr : ∀ q ∈ Icc 0 t, ∀ x, 0 < r q x) :
    LogTestClosure (torusVolume d) ρ r P e R (torusTests N e) s :=
  h.closure_for (h.derivatives.admissible e N) rfl he hs hm hp hmass hr

end JabinWang
