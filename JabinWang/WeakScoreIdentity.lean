import JabinWang.ScoreEvolution
import JabinWang.EntropyDefect
import JabinWang.MaterialComparison

/-!
# The common entropy defect in the weak comparison

The divergence of the external field may be clipped on a null set.
The kernel divergence is recovered as the limit of the off-diagonal
regularizations. These are the two terms in the original (8).
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q : ℝ → (Fin N → Cell d) → ℝ} {v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {K G t s σ σN c : ℝ}

theorem ParticleTestingData.weak_defect (h : ParticleTestingData q w e F t)
    (hN : 0 < N) (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hF : BoundedDivergence F f e) (hs : s ∈ Icc 0 t) (hf : FisherData q w s)
    (hdiv : R.divF = fun _ => boundedDiv f (divergenceSize f))
    (v : ℝ → Cell d → ℝ) (Q : ℝ → InteractionFields (Cell d) d) (σN : ℝ) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    let u := densityScore q w
    let δ := empiricalDivergence q u e (kernelFields 0 U 0 0) s
    let J := weakIntegralsAt (torusVolume d) q v u e Q (materialEquation Q e R) s δ
    logPairing m (q s) (q s) + entropyDefect q w f κ σN s =
      logPairing m (q 0) (q 0) - J.divF - J.divEmp / N -
        σN * scoreEnergy (particleLaw m q s) u := by
  intro m u δ J
  haveI : IsFiniteMeasure (particleLaw m q s) := particleLaw_finite h.measurable h.nonneg
    (fun a ha => h.mass a (Icc_subset_Icc_right hs.2 ha))
  obtain ⟨hu, hr⟩ := h.coordinates he hs hf
  have hd : kernelParticleDivergence (particleLaw m q s) κ = δ :=
    hk.divergence_eq (fun i l hil => relative_ae_particleLaw q s i l hil) hu hr
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [entropyDefect, add_sub_cancel]
  dsimp only [entropyCeiling, J, weakIntegralsAt, materialEquation]
  rw [hd, mul_div_cancel_left₀ _ hn, hdiv, hF.distributional.externalField.divergence_pairing q hs]

theorem MaterialComparison.ae_identity
    (h : MaterialComparison q v (densityScore q w) e Q R
      (empiricalDivergence q (densityScore q w) e (kernelFields 0 U 0 0)) σ σN t c K G)
    (hN : 0 < N) (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K) (hK : 0 ≤ K)
    (hF : BoundedDivergence F f e) (hdiv : R.divF = fun _ => boundedDiv f (divergenceSize f))
    (hq : ParticleTestingData q w e F t) (hf : FisherData q w t) (hv : TraceReference v t c)
    (h0 : EntropyEndpoint (Measure.pi fun _ => torusVolume d) (q 0) (productDensity N (v 0))) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    let u := densityScore q w
    let b := referenceScore (N := N) e v Q
    let H := fun s => particleEntropy (torusVolume d) (q s) (v s)
    let D := entropyDefect q w f κ σN
    let I := reducedInteraction (torusVolume d) q v u e Q
    ∀ᵐ s ∂volume.restrict (Icc 0 t), H s + D s / N =
      H 0 + (∫ a in (0 : ℝ)..s, I a) + scoreDiffusion (particleLaw m q s) u b σ σN / N := by
  intro m u b H D I
  have hbound (a : ℝ) (_ : a ∈ Icc 0 t) (x : Cell d) :
      |(materialEquation Q e R).divF a x| ≤ divergenceSize f := by
    dsimp only [materialEquation]
    rw [hdiv]
    exact boundedDiv_bound f (show 0 ≤ divergenceSize f from ENNReal.toReal_nonneg) x
  filter_upwards [h.steps, ae_restrict_mem measurableSet_Icc] with s hstep hs
  obtain ⟨T, hT⟩ := hstep
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hw := (hT.toWeakFieldStep hN hs.1 he hK hq.measurable hq.nonneg
    (fun a ha => hq.mass a (hsub ha)) (fun a ha =>
      ⟨hv.pos (hsub ha), hv.measurable (hsub ha), (hv.density a (hsub ha)).2⟩)
    (fun a ha => h.bounds a (hsub ha)) (fun a ha => hbound a (hsub ha))).1
  exact hw.score_identity hN h0 (hq.weak_defect hN he hk hF hs (hf.restrict hs.2) hdiv v Q σN)

end JabinWang
