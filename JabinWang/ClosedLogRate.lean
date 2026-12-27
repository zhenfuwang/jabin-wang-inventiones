import JabinWang.MaterialLogRate

/-!
# Full time integrability of the material comparison rate

Use the terminal Fisher bound on the particle side. The reference
equation controls its material derivative. There is no separate
external velocity term in this calculation.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {v : ℝ → Cell d → ℝ}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {K G t σ σN δ M c : ℝ}

theorem ParticleTestingData.material_integrability (h : ParticleTestingData ρ w e F t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hf : FisherData ρ w t) (hK : 0 ≤ K)
    (hv : TraceReference v t c) (hs : ReferenceSlab v P R t)
    (hp : HessianPower P t M) (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (heq : SlabEquation v P (materialEquation P e R) e σ t)
    (hd : StronglyMeasurable (Function.uncurry R.drift))
    (hk : KernelActions (torusVolume d) ρ v (densityScore ρ w) e P (materialEquation P e R) t δ) :
    Integrable (materialLogRate v (densityScore ρ w) e P R σN)
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) ∧
    IntervalIntegrable (reducedInteraction (torusVolume d) ρ v (densityScore ρ w) e P)
      volume 0 t := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := particleLaw m ρ t
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg h.mass
  have hu := (h.coordinates he (right_mem_Icc.mpr ht) hf).1
  have hlo (s) (hs : s ∈ Icc 0 t) := (hv.density s hs).1
  have hw := hs.score_mem (ρ := ρ) he hv.positive hlo hP
  have hi := h.integrable_hessian ht he hf hs hp
  have htime := materialEquation_time_measurable (e := e) hs.time hd hs.grad
  have hdt : Integrable (liftRatio N v (materialEquation P e R).dt) μ :=
    integrable_finset_sum Finset.univ fun i _ => hs.integrable_ratio hv.positive hlo i
      (heq.integrable_time ht htime i (hi i))
  have hc (i : Fin N) : MemLp (vectorCorrection (torusVolume d) v P e i) 2 μ :=
    (hk.empirical i).sub (hk.mean i)
  have hV (i : Fin N) k : MemLp (matrixFluctuation (torusVolume d) v P i k) ∞ μ := by
    refine memLp_top_of_bound (hk.matrix i k) (2 * K) ?_
    filter_upwards [particleLaw_time m ρ t] with z hz
    haveI : IsProbabilityMeasure (referenceLaw (torusVolume d) v z.1) :=
      isProbabilityMeasure_withDensity_of_mass (fun x => (hv.pos hz x).le) (hv.density _ hz).2
    rw [Real.norm_eq_abs]
    exact matrixFluctuation_bound hK (hP _ hz).matrix_meas (hP _ hz).matrix_bound i k z.2
  have hH := fun i k => hs.weighted_log he hv.positive hlo hu hw i k (hi i)
  have hr (s) (h : s ∈ Icc 0 t) :=
    And.intro (hv.pos h) (And.intro (hv.measurable h) (hv.density s h).2)
  exact ⟨(materialLogRate_integral hdt hu hw hc hV hH).1,
    (integrated_interaction ht he h.measurable h.nonneg hr hu hw hk.empirical hk.mean
      hV hH hk.empirical_div hk.mean_div).2⟩

theorem ParticleTestingData.integrable_log_rate (h : ParticleTestingData ρ w e F t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hf : FisherData ρ w t) (hK : 0 ≤ K)
    (hv : TraceReference v t c) (hs : ReferenceSlab v P R t)
    (hp : HessianPower P t M) (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (heq : SlabEquation v P (materialEquation P e R) e σ t)
    (hd : StronglyMeasurable (Function.uncurry R.drift))
    (hk : KernelActions (torusVolume d) ρ v (densityScore ρ w) e P (materialEquation P e R) t δ) :
    Integrable (materialLogRate v (densityScore ρ w) e P R σN)
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) :=
  (h.material_integrability (σN := σN) ht he hf hK hv hs hp hP heq hd hk).1

end JabinWang
