import JabinWang.ParticleVersion

/-!
# Invariance of Definition 2 under changes of density version

All space-time equalities include the unweighted cell measure, so the
Fisher integrand and its convention on the vacuum are preserved. The
kernel actions depend only on the associated particle measures.
-/

namespace JabinWang
open MeasureTheory Set Filter

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {σN t s : ℝ}

namespace ParticleVersion

theorem entropy_integrable {a b : (Fin N → Cell d) → ℝ}
    (he : a =ᵐ[Measure.pi (fun _ => torusVolume d)] b)
    (ha : Integrable (fun x => a x * Real.log (a x)) (Measure.pi fun _ => torusVolume d)) :
    Integrable (fun x => b x * Real.log (b x)) (Measure.pi fun _ => torusVolume d) := by
  refine ha.congr ?_
  filter_upwards [he] with x hx
  rw [hx]

theorem gradient (h : ParticleVersion ρ q t)
    (hg : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient q w e s := by
  filter_upwards [h.agree, hg] with s he hs
  intro i j φ hφ
  rw [← hs i j φ hφ]
  exact integral_congr_ae (he.symm.mul (ae_eq_refl _))

omit [InnerProductSpace ℝ E] in
theorem fisher (h : ParticleVersion ρ q t) (hst : s ≤ t) (hf : FisherData ρ w s) :
    FisherData q w s := by
  have he := h.on_prefix hst
  refine ⟨hf.measurable, fun i => ?_, fun i => (hf.fisher i).congr ?_⟩
  · filter_upwards [he, hf.vacuum i] with z hz hv
    exact fun hq => hv (hz.trans hq)
  · filter_upwards [he] with z hz
    exact congrArg (‖w i z‖ ^ 2 / ·) hz

theorem current (h : ParticleVersion ρ q t) (hf : InteriorCurrent ρ F e t) :
    InteriorCurrent q F e t := by
  intro φ hφ η hη
  refine (hf φ hφ η hη).congr ?_
  filter_upwards [h.on_prefix le_rfl] with z hz
  simp only [Function.uncurry] at hz
  rw [hz]

/-- Equality of the full space-time pairing, including the time-zero
value and the drift defined by the distributional kernel. -/
theorem equation (h : ParticleVersion ρ q t) (ht : 0 ≤ t)
    (heq : InteriorParticleEquation ρ e F κ σN t) :
    InteriorParticleEquation q e F κ σN t := by
  intro φ hφ η hη
  have hpair {s : ℝ} (hs : ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] q s)
      (ψ : (Fin N → Cell d) → ℝ) :
      (∫ x, ρ s x * ψ x ∂Measure.pi fun _ => torusVolume d) =
        ∫ x, q s x * ψ x ∂Measure.pi fun _ => torusVolume d :=
    integral_congr_ae (hs.mul (ae_eq_refl ψ))
  refine Eq.trans ?_ ((heq _ hφ _ hη).trans (congrArg Neg.neg ?_))
  · apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [h.agree] with s hs
    rw [hpair hs, hpair h.initial]
  · apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [h.agree, h.slice] with s hs hslice
    unfold kernelConfiguration
    rw [hpair hs, hpair hs, hslice]

omit [InnerProductSpace ℝ E] in
/-- The dissipation term uses the measure on all earlier times.
The two entropy terms also use the indicated single slices. -/
theorem dissipation (h : ParticleVersion ρ q t)
    (hd : ∀ᵐ s ∂volume.restrict (Icc 0 t), KernelDissipation ρ w f κ σN s) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), KernelDissipation q w f κ σN s := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have he {s} (hs : ρ s =ᵐ[m] q s) :
      logPairing m (ρ s) (ρ s) = logPairing m (q s) (q s) := by
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [hx]
  filter_upwards [h.agree, hd, ae_restrict_mem measurableSet_Icc] with s hs hds hst
  have hh (i : Fin N) :
      (∫ z, ‖w i z‖ ^ 2 / ρ z.1 z.2 ∂(volume.restrict (Ioc 0 s)).prod m) =
        ∫ z, ‖w i z‖ ^ 2 / q z.1 z.2 ∂(volume.restrict (Ioc 0 s)).prod m := by
    apply integral_congr_ae
    filter_upwards [h.on_prefix hst.2] with z hz
    exact congrArg (‖w i z‖ ^ 2 / ·) hz
  unfold m at he hh
  dsimp only [KernelDissipation] at hds ⊢
  simpa only [he hs, he h.initial, h.law hst.2, hh] using hds

end ParticleVersion

/-- The equations and inequality hold for any normalized representative. -/
theorem InteriorEntropySolution.congr (h : InteriorEntropySolution ρ w e F f κ σN t)
    (ht : 0 ≤ t) (he : ParticleVersion ρ q t) (hp : ∀ s x, 0 ≤ q s x)
    (hm : ∀ s ∈ Icc 0 t, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1) :
    InteriorEntropySolution q w e F f κ σN t := by
  refine ⟨he.measurable', hp, hm, ParticleVersion.entropy_integrable he.initial h.initial, ?_,
    he.gradient h.gradient, ?_, he.current h.current, he.equation ht h.equation,
    he.dissipation h.dissipation⟩
  · filter_upwards [h.entropy, he.agree] with s hi hs
    exact ParticleVersion.entropy_integrable hs hi
  · filter_upwards [h.fisher, ae_restrict_mem measurableSet_Icc] with s hf hs
    exact he.fisher hs.2 hf

end JabinWang
