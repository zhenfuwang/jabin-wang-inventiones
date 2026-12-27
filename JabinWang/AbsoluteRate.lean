import JabinWang.MovingObservables

/-!
# The production rate in (8)

The empirical divergence is evaluated by integration by parts against
the particle score. This gives one integrable rate on the whole time
interval, also when the divergence of the kernel is a distribution.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields Finset
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The right hand side of (8) after moving the Fisher term to the right. -/
noncomputable def absoluteRate (u : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (f : Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (σN : ℝ) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  let b := empiricalPotential (N := N) e (kernelFields 0 U 0 0)
  (-liftSum N (fun _ => f) z) + (∑ i, ⟪u i z, b i z⟫) - σN * ∑ i, ‖u i z‖ ^ 2

variable {q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {K t s σN : ℝ}

theorem ParticleTestingData.absolute_integral (h : ParticleTestingData q w e F t)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    (hs : s ∈ Icc 0 t) (hf : FisherData q w s) (σN : ℝ) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    let μ := particleLaw m q s
    let g := absoluteRate (densityScore q w) e f U σN
    Integrable g μ ∧
      entropyCeiling q w f κ σN s = logPairing m (q 0) (q 0) + ∫ z, g z ∂μ := by
  intro m μ g
  let u := densityScore q w
  let b := empiricalPotential (N := N) e (kernelFields 0 U 0 0)
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg
    (fun a ha => h.mass a (Icc_subset_Icc_right hs.2 ha))
  obtain ⟨hu, hr⟩ := h.coordinates he hs hf
  have hv : ∀ i, MemLp (b i) 2 μ := hk.empirical_mem e
  have hext := (hF.integrable_sum (ρ := q) hs).1
  have hx (i) : Integrable (fun z => ⟪u i z, b i z⟫) μ :=
    integrable_score_inner (hu i) (hv i)
  have hi (i) : Integrable (fun z => ‖u i z‖ ^ 2) μ :=
    (hu i).integrable_norm_pow (p := 2) (by decide)
  have hx' := integrable_finset_sum univ fun i _ => hx i
  have hi' := (integrable_finset_sum univ fun i _ => hi i).const_mul σN
  have hd : kernelParticleDivergence μ κ = -scoreCross μ u b :=
    hk.divergence_eq (fun i l hil => relative_ae_particleLaw q s i l hil) hu hr
  refine ⟨(hext.neg'.add hx').sub hi', ?_⟩
  change logPairing m (q 0) (q 0) - (∫ z, liftSum N (fun _ => f) z ∂μ) -
    kernelParticleDivergence μ κ - σN * scoreEnergy μ u = _
  dsimp only [g, absoluteRate]
  erw [hd, integral_sub (hext.neg'.add hx') hi', integral_add hext.neg' hx', integral_neg,
    integral_const_mul, integral_finset_sum univ (fun i _ => hx i),
    integral_finset_sum univ (fun i _ => hi i)]
  unfold scoreEnergy scoreCross
  dsimp only [b, u]
  ring

theorem ParticleTestingData.ceiling_balance (h : ParticleTestingData q w e F t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hF : BoundedDivergence F f e) (hf : FisherData q w t) (σN : ℝ) :
    let g := absoluteRate (densityScore q w) e f U σN
    Integrable g (particleLaw (Measure.pi fun _ => torusVolume d) q t) ∧
    entropyCeiling q w f κ σN 0 =
      logPairing (Measure.pi fun _ => torusVolume d) (q 0) (q 0) ∧
    IntegralBalance (entropyCeiling q w f κ σN) (particlePairing q g) t := by
  intro g
  have hi := (h.absolute_integral he hk hF (right_mem_Icc.mpr ht) hf σN).1
  have ha := (h.absolute_integral he hk hF (left_mem_Icc.mpr ht) (hf.restrict ht) σN).2
  simp [particleLaw] at ha
  refine ⟨hi, ha, (particleLaw_integral ht h.measurable h.nonneg hi).2, fun s hs => ?_⟩
  obtain ⟨hi', he'⟩ := h.absolute_integral he hk hF hs (hf.restrict hs.2) σN
  rw [ha, he', add_sub_cancel_left]
  exact (particleLaw_integral hs.1 h.measurable h.nonneg hi').1

end JabinWang
