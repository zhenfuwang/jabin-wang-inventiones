import JabinWang.CompactLimits

/-!
# A uniform bound for cumulative Fisher information

The divergence action in (8) is a pairing of the particle score with
a bounded empirical potential. Young's inequality absorbs half the
diffusion. The resulting estimate is uniform in the endpoint and uses
no test of the equation up to the terminal time.
-/

namespace JabinWang
open MeasureTheory Set Finset InteractionFields
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {K t s σN : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

/-- The external divergence is integrable on the law by absolute
continuity of its time-position marginals. -/
theorem BoundedDivergence.integrable_sum (h : BoundedDivergence F f e)
    (hs : s ∈ Icc 0 t) [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)] :
    Integrable (liftSum N (fun _ => f)) (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) ∧
    (∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s,
      |liftSum N (fun _ => f) z| ≤ N * divergenceSize f) := by
  let m := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
  have ha : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)),
      |f z.2| ≤ divergenceSize f :=
    Measure.quasiMeasurePreserving_snd.ae h.distributional.externalField.div_bound
  have hb : ∀ᵐ z ∂m, |liftSum N (fun _ => f) z| ≤ N * divergenceSize f := by
    filter_upwards [particleLaw_ae_timePosition ρ hs ha] with z hz
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hz i).trans_eq (by simp))
  have hm : Measurable (liftSum N (fun _ => f)) :=
    Finset.measurable_sum univ fun i _ =>
      h.div_measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  exact ⟨(memLp_top_of_bound hm.aestronglyMeasurable _ (by
    simpa only [Real.norm_eq_abs] using hb)).integrable le_top, hb⟩

theorem BoundedDivergence.external_cost (h : BoundedDivergence F f e)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ u x, 0 ≤ ρ u x)
    (hmass : ∀ u ∈ Icc 0 t, (∫ x, ρ u x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hs : s ∈ Icc 0 t) :
    -(∫ z, liftSum N (fun _ => f) z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s) ≤
      N * s * divergenceSize f := by
  have hm' := fun u hu => hmass u (Icc_subset_Icc_right hs.2 hu)
  haveI := particleLaw_finite hm hp hm'
  let m := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
  have hb := (h.integrable_sum (ρ := ρ) hs).2
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := m) (N * divergenceSize f)) ?_).trans_eq ?_
  · simpa only [Real.norm_eq_abs] using hb
  · rw [integral_const, measureReal_def, particleLaw_mass hm hp hm', ENNReal.toReal_ofReal hs.1,
      smul_eq_mul]
    ring

theorem KernelSplit.empirical_mem [IsFiniteMeasure μ] (hk : KernelSplit κ W U K)
    (e : Fin d → E) (i : Fin N) :
    MemLp (empiricalPotential e (kernelFields 0 U 0 0) i) 2 μ := by
  exact (sum_memLp_top (μ := μ) (e := e) (g := fun j => particleRow (U j) i)
    (fun j => particleRow_memLp (hk.vector_meas j) (hk.vector_bound j) i)).mono_exponent le_top

theorem KernelSplit.empirical_bound (hk : KernelSplit κ W U K) (hK : 0 ≤ K) (he : Orthonormal ℝ e)
    (i : Fin N) (z : ℝ × (Fin N → Cell d)) :
    ‖empiricalPotential e (kernelFields 0 U 0 0) i z‖ ≤ d * K := by
  refine empiricalPotential_bound (N := N) he
    (P := kernelFields 0 U 0 0) (G := 0) (s := z.1) ?_ i z.2
  exact ⟨fun _ => measurable_const, fun _ _ _ => by simpa [kernelFields, translatedMatrix] using hK,
    fun j => (hk.vector_meas j).comp (measurable_fst.sub measurable_snd),
    fun j x y => hk.vector_bound j _, fun _ _ => by simp [kernelFields]⟩

/-- The two terms on the left are retained together. The potential
bound is componentwise, as in the definition of the kernel norm. -/
theorem ParticleTestingData.entropy_budget (h : ParticleTestingData ρ w e F t)
    (hs : s ∈ Icc 0 t) (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : KernelSplit κ W U K) (hK : 0 ≤ K) (hF : BoundedDivergence F f e)
    (hd : KernelDissipation ρ w f κ σN s)
    (hu : ∀ i, MemLp (densityScore ρ w i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hr : ∀ i l, i ≠ l → ∀ j, RelativeCoordinate
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) i l j (fun _ => 1)
      (fun z => ⟪densityScore ρ w i z, e j⟫)) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    logPairing m (ρ s) (ρ s) + σN / 2 * scoreEnergy (particleLaw m ρ s) (densityScore ρ w) ≤
      logPairing m (ρ 0) (ρ 0) + N * s * ((d * K) ^ 2 / (2 * σN) + divergenceSize f) := by
  intro m
  let μ := particleLaw m ρ s
  let b := empiricalPotential (N := N) e (kernelFields 0 U 0 0)
  have hm := fun q hq => h.mass q (Icc_subset_Icc_right hs.2 hq)
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg hm
  have ha : RelativeAC μ := fun i l hil => relative_ae_particleLaw ρ s i l hil
  have hb : ∀ i, MemLp (b i) 2 μ := hk.empirical_mem e
  have hw := scoreEnergy_le_of_bound hs.1 h.measurable h.nonneg hm hb
    (fun i q _ x => hk.empirical_bound hK he i (q, x))
  have hcost := div_le_div_of_nonneg_right hw (by positivity : 0 ≤ 2 * σN)
  have hext := hF.external_cost h.measurable h.nonneg h.mass hs
  dsimp only [KernelDissipation] at hd
  rw [← scoreEnergy_densityScore h.measurable h.nonneg, hk.divergence_eq ha hu hr] at hd
  change _ + _ * scoreEnergy μ _ ≤ _ - _ - -scoreCross μ _ b at hd
  change _ + _ * scoreEnergy μ _ ≤ _
  rw [mul_div_assoc] at hcost
  linarith only [hd, hext, hcost, scoreCross_young hσ hu hb]

theorem InteriorEntropySolution.testing {σN : ℝ}
    (h : InteriorEntropySolution ρ w e F f κ σN t) : ParticleTestingData ρ w e F t :=
  ⟨h.measurable, h.nonneg, h.mass, h.gradient, h.fisher, h.current⟩

theorem InteriorEntropySolution.entropy_budget (h : InteriorEntropySolution ρ w e F f κ σN t)
    (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : KernelSplit κ W U K) (hK : 0 ≤ K) (hF : BoundedDivergence F f e) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      logPairing m (ρ s) (ρ s) + σN / 2 * scoreEnergy (particleLaw m ρ s) (densityScore ρ w) ≤
        logPairing m (ρ 0) (ρ 0) + N * s * ((d * K) ^ 2 / (2 * σN) + divergenceSize f) := by
  intro m
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.dissipation,
    relativeTests_particleLaw h.measurable h.nonneg h.mass he h.fisher h.gradient]
    with s hs hd hu
  exact h.testing.entropy_budget hs hσ he hk hK hF hd hu.1 hu.2.1

end JabinWang
