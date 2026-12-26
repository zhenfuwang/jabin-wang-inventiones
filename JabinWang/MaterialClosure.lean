import JabinWang.AveragedGradient
import JabinWang.AveragedLimits
import JabinWang.IteratedClosure
import JabinWang.MaterialTests
import JabinWang.MaterialLog

/-!
# Logarithmic testing in the presence of an integrable drift

First average in time, then smooth in all variables. At fixed averaging
scale the averaged time derivative is bounded by the oscillation of the
logarithm divided by that scale. The transport term converges by
domination with the drift in the particle marginal.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {s t : ℝ}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d} {e : Fin d → E}
  {R : ReferenceEquation (Cell d) E} {p : ℝ × Cell d → ℝ} {b : Cell d → ℝ}
  {h : ℕ → ℝ} {L : DerivativeClass d}

/-- The two limits needed for fields in a derivative class. The
intermediate approximant is the specified time average. -/
def DerivativeClass.Approximable (L : DerivativeClass d) (ν : Measure (ℝ × Cell d))
    (h : ℕ → ℝ) : Prop :=
  ∀ f, L.holds f →
    LpApproximation ν 1 (fun n => timeAverage (h n) f) f ∧
    ∀ n, LpApproximation ν 1 (smoothSeq (cellTimeVolume d) (timeAverage (h n) f))
      (timeAverage (h n) f)

theorem exponentialClass_approximable
    (hh : ∀ n, h n ∈ Ioc 0 1) (htend : Tendsto h atTop (𝓝 0)) (i : Fin N)
    (hp : ∀ q x, 0 ≤ ρ q x)
    (hi : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (he : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d)))) :
    (exponentialClass d).Approximable ((particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map
      (timePosition i)) h := by
  intro f hf
  change HasLocalExpMoment f at hf
  refine ⟨timeAverage_weighted i hh htend hf hp hi he, fun n => ?_⟩
  have hx := hf.timeAverage (hh n).1
  exact smoothSeq_weighted i hx.locallyIntegrable hx hp hi he

theorem MaterialLog.averaged (hr : MaterialLog r P e R p b L) {u : ℝ} (hu : 0 < u) :
    PeriodicDerivatives (timeAverage u (fun z => Real.log (r z.1 z.2)))
      (timeAverage u (ParticleTest.logData r P e R).dt)
      (fun j => timeAverage u (logComponent r P j))
      (fun k => timeAverage u ((ParticleTest.logData r P e R).hessian k)) := by
  have hd := hr.derivatives
  exact ⟨timeAverage_continuous hd.continuous _, fun a => timeAverage_periodic (hd.periodic a) _,
    timeAverage_locallyIntegrable hr.time_measurable hd.time_integrable hu,
    fun j => timeAverage_locallyIntegrable (hr.measurable_grad j) (hd.grad_integrable j) hu,
    fun k => timeAverage_locallyIntegrable (L.measurable (hr.hessian k)) (hd.hess_integrable k) hu,
    hd.time.timeAverage hd.continuous.measurable hd.continuous.locallyIntegrable
      hr.time_measurable hd.time_integrable hu,
    fun j => (hd.grad j).timeAverage hd.continuous.measurable hd.continuous.locallyIntegrable
      (hr.measurable_grad j) (hd.grad_integrable j) hu,
    fun k => (hd.hess k).timeAverage (hr.measurable_grad _) (hd.grad_integrable _)
      (L.measurable (hr.hessian k)) (hd.hess_integrable k) hu⟩

noncomputable def averagedTests (r : ℝ → Cell d → ℝ) (e : Fin d → E) (h : ℕ → ℝ)
    (n m : ℕ) : ParticleTest (Cell d) E d :=
  classicalTest e (smoothSeq (cellTimeVolume d)
    (timeAverage (h n) (fun z => Real.log (r z.1 z.2))) m)

set_option maxHeartbeats 700000 in
/-- The two summands of the material derivative are also integrable
separately on every smooth test. -/
theorem MaterialLog.marginal_of_approximation (hr : MaterialLog r P e R p b L)
    (hh : ∀ n, h n ∈ Ioc 0 1) (htend : Tendsto h atTop (𝓝 0)) (i : Fin N)
    (hp : ∀ q x, 0 ≤ ρ q x)
    (hi : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (he : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (happ : L.Approximable ((particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map
      (timePosition i)) h)
    (hμ : IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hv : let ν := (particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i)
          Integrable (Function.uncurry R.drift) ν ∧ Integrable (fun z => b z.2) ν) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    let ν := μ.map (timePosition i)
    let S := averagedTests r e h
    let T := ParticleTest.logData r P e (materialEquation P e R)
    (IteratedApproximation ν 1 (fun n m => (materialTest R (S n m)).dt) T.dt ∧
      IteratedApproximation ν 2 (fun n m => (S n m).grad) T.grad ∧
      ∀ k, IteratedApproximation ν 1 (fun n m => (S n m).hessian k) (T.hessian k)) ∧
    ∀ n m, Integrable (fun z => (S n m).dt (timePosition i z)) μ ∧
      Integrable (fun z => ⟪R.lift i z, (S n m).grad (timePosition i z)⟫) μ := by
  intro μ ν S T
  have hπ : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hac : ν ≪ cellTimeVolume d := timePosition_ac ρ s i
  obtain ⟨C, hC⟩ := hr.bounded
  obtain ⟨B, hB⟩ := hr.gradient
  have hd := hr.derivatives
  have ha (n) := hr.averaged (hh n).1
  have ht : IteratedApproximation ν 1 (fun n m => (S n m).dt)
      (ParticleTest.logData r P e R).dt := by
    simp only [S, averagedTests, fun n => (ha n).time_eq e]
    exact iterated_time_limit_of_average i hh htend hr.time_measurable hd.time_integrable
      (fun n => ⟨_, hd.time.timeAverage_bound hd.continuous hC hr.time_measurable
        hd.time_integrable (hh n).1⟩) (L.measurable hr.time) (L.locallyIntegrable hr.time)
      (happ _ hr.time).1 hr.error hv.2 hp hi he
  have hg : IteratedApproximation ν 2 (fun n m => (S n m).grad)
      (ParticleTest.logData r P e R).grad ∧
      IteratedApproximation ν 1
        (fun n m z => ⟪R.drift z.1 z.2, (S n m).grad z⟫)
        (fun z => ⟪R.drift z.1 z.2, (ParticleTest.logData r P e R).grad z⟫) := by
    simp only [S, averagedTests, fun n => (ha n).grad_eq e]
    exact iterated_gradient hac hh htend hr.measurable_grad hB e hv.1
  constructor
  · dsimp only [T]
    rw [← materialTest_log]
    refine ⟨ht.add hg.2 le_rfl, hg.1, fun k => ?_⟩
    simp only [S, averagedTests, fun n => (ha n).hessian_eq e]
    exact ⟨_, happ _ (hr.hessian k)⟩
  · intro n m
    exact ⟨memLp_one_iff_integrable.mp (((ht.choose_spec.2 n).pullback hπ).terms m),
      memLp_one_iff_integrable.mp (((hg.2.choose_spec.2 n).pullback hπ).terms m)⟩

set_option maxHeartbeats 700000 in
/-- The two summands of the material derivative are also integrable
separately on every smooth test. -/
theorem MaterialLog.marginal (hr : MaterialLog r P e R p b)
    (hh : ∀ n, h n ∈ Ioc 0 1) (htend : Tendsto h atTop (𝓝 0)) (i : Fin N)
    (hp : ∀ q x, 0 ≤ ρ q x)
    (hi : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (he : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (hμ : IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hv : let ν := (particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i)
          Integrable (Function.uncurry R.drift) ν ∧ Integrable (fun z => b z.2) ν) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    let ν := μ.map (timePosition i)
    let S := averagedTests r e h
    let T := ParticleTest.logData r P e (materialEquation P e R)
    (IteratedApproximation ν 1 (fun n m => (materialTest R (S n m)).dt) T.dt ∧
      IteratedApproximation ν 2 (fun n m => (S n m).grad) T.grad ∧
      ∀ k, IteratedApproximation ν 1 (fun n m => (S n m).hessian k) (T.hessian k)) ∧
    ∀ n m, Integrable (fun z => (S n m).dt (timePosition i z)) μ ∧
      Integrable (fun z => ⟪R.lift i z, (S n m).grad (timePosition i z)⟫) μ :=
  hr.marginal_of_approximation hh htend i hp hi he
    (exponentialClass_approximable hh htend i hp hi he) hμ hv

/-- A diagonal subsequence gives all the limits required at an endpoint.
Only the choice of subsequence depends on that endpoint. -/
theorem MaterialLog.closure_of_approximation (hr : MaterialLog r P e R p b L)
    (hh : ∀ n, h n ∈ Ioc 0 1) (htend : Tendsto h atTop (𝓝 0))
    (he : Orthonormal ℝ e) (hs : s ∈ Icc 0 t)
    (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hpos : ∀ q ∈ Icc 0 t, ∀ x, 0 < r q x)
    (hi : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (hent : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (happ : ∀ i : Fin N, L.Approximable
      ((particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i)) h)
    (hv : ∀ i : Fin N,
      let ν := (particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i)
      Integrable (Function.uncurry R.drift) ν ∧ Integrable (fun z => b z.2) ν) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    let S := averagedTests r e h
    LogTestClosure (torusVolume d) ρ r P e (materialEquation P e R) (materialTests N e R S) s ∧
      ∀ n m i, Integrable (fun z => (S n m).dt (timePosition i z)) μ ∧
        Integrable (fun z => ⟪R.lift i z, (S n m).grad (timePosition i z)⟫) μ := by
  intro μ S
  let mN := Measure.pi (fun _ : Fin N => torusVolume d)
  have hμ : IsFiniteMeasure μ :=
    particleLaw_finite hm hp (fun q hq => hmass q (Icc_subset_Icc_right hs.2 hq))
  have hlim (i) := hr.marginal_of_approximation hh htend i hp hi hent (happ i) hμ (hv i)
  have ht : ({0, s} : Set ℝ) ⊆ Icc 0 t := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨left_mem_Icc.mpr (hs.1.trans hs.2), hs⟩
  refine ⟨LogTestClosure.of_iterated (fun n m => materialTest R (S n m))
    (fun q _ => ⟨hm.of_uncurry_left, hp q⟩) (fun q hq => hpos q (ht hq))
    (fun n m => ⟨n, m, rfl⟩) ?_ ?_ (fun i => (hlim i).1), fun n m i => (hlim i).2 n m⟩
  · intro n m i k
    exact torusTests_hessian he (smoothSeq (cellTimeVolume d)
      (timeAverage (h n) (fun z => Real.log (r z.1 z.2))) m) i k
  · intro q hq i
    obtain ⟨C, hb⟩ := hr.bounded
    haveI : IsProbabilityMeasure (mN.withDensity (fun x => ENNReal.ofReal (ρ q x))) :=
      isProbabilityMeasure_withDensity_of_mass (hp q) (hmass q (ht hq))
    exact iterated_trace hh htend hr.derivatives.continuous hb q

/-- A diagonal subsequence gives all the limits required at an endpoint.
Only the choice of subsequence depends on that endpoint. -/
theorem MaterialLog.closure (hr : MaterialLog r P e R p b)
    (hh : ∀ n, h n ∈ Ioc 0 1) (htend : Tendsto h atTop (𝓝 0))
    (he : Orthonormal ℝ e) (hs : s ∈ Icc 0 t)
    (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hpos : ∀ q ∈ Icc 0 t, ∀ x, 0 < r q x)
    (hi : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (hent : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (hv : ∀ i : Fin N,
      let ν := (particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i)
      Integrable (Function.uncurry R.drift) ν ∧ Integrable (fun z => b z.2) ν) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    let S := averagedTests r e h
    LogTestClosure (torusVolume d) ρ r P e (materialEquation P e R) (materialTests N e R S) s ∧
      ∀ n m i, Integrable (fun z => (S n m).dt (timePosition i z)) μ ∧
        Integrable (fun z => ⟪R.lift i z, (S n m).grad (timePosition i z)⟫) μ :=
  hr.closure_of_approximation hh htend he hs hm hp hmass hpos hi hent
    (fun i => exponentialClass_approximable hh htend i hp hi hent) hv

end JabinWang
