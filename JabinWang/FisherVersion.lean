import JabinWang.CanonicalFisher
import JabinWang.IntegralBalance
import JabinWang.ParticleVersion

/-!
# Time integration of the relative Fisher information of the input law

A change of density on an exceptional set of times preserves the two
space-time scores and the integrals on all shorter intervals. Fubini
identifies the derivative of the integrated energy.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {r : ℝ → Cell d → ℝ} {s t : ℝ} {e : Fin d → E}

noncomputable def fisherRate (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r : ℝ → Cell d → ℝ) : ℝ → ℝ :=
  spatialFisher (Measure.pi fun _ => torusVolume d) ρ (densityScore ρ w - canonicalScore N e r)

structure RelativeFisherData (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r : ℝ → Cell d → ℝ) (t : ℝ) : Prop where
  particle : ∀ i, MemLp (densityScore ρ w i) 2
    (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)
  reference : ∀ i, MemLp (canonicalScore N e r i) 2
    (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)
  integral : IntegralBalance (fisherIntegral ρ w e r) (fisherRate ρ w e r) t

namespace ParticleVersion

theorem score_eq (h : ParticleVersion ρ q t) (hs : s ≤ t)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (i : Fin N) :
    densityScore ρ w i =ᵐ[particleLaw (Measure.pi fun _ => torusVolume d) ρ s] densityScore q w i := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [h.on_prefix hs] with z hz
  simp only [Function.uncurry] at hz
  simp only [densityScore, hz]

theorem fisher_integral (h : ParticleVersion ρ q t) (hs : s ≤ t)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (r : ℝ → Cell d → ℝ) :
    fisherIntegral ρ w e r s = fisherIntegral q w e r s := by
  unfold fisherIntegral relativeInformation
  rw [← h.law hs]
  refine congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun i _ => integral_congr_ae ?_)
  filter_upwards [h.score_eq hs w i] with z hz
  simp only [Pi.sub_apply, hz]

theorem fisher_rate (h : ParticleVersion ρ q t)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (r : ℝ → Cell d → ℝ) :
    fisherRate ρ w e r =ᵐ[volume.restrict (Icc 0 t)] fisherRate q w e r := by
  filter_upwards [h.agree] with s hs
  refine congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun i _ => integral_congr_ae ?_)
  filter_upwards [hs] with x hx
  simp only [Pi.sub_apply, densityScore, hx]

theorem relative_fisher (h : ParticleVersion ρ q t) (ht : 0 ≤ t)
    (hq : ∀ a x, 0 ≤ q a x)
    (hu : ∀ i, MemLp (densityScore q w i) 2
      (particleLaw (Measure.pi fun _ => torusVolume d) q t))
    (hb : ∀ i, MemLp (canonicalScore N e r i) 2
      (particleLaw (Measure.pi fun _ => torusVolume d) q t)) :
    RelativeFisherData ρ w e r t := by
  have he (s) (hs : s ∈ Icc 0 t) : fisherIntegral ρ w e r s =
      ∫ u in (0 : ℝ)..s, fisherRate q w e r u := by
    rw [h.fisher_integral hs.2]
    have hμ := particleLaw_mono (Measure.pi fun _ : Fin N => torusVolume d) q hs.2
    exact (scoreEnergy_sub_eq_integral_spatialFisher hs.1 h.measurable' hq
      (fun i => (hu i).mono_measure hμ) (fun i => (hb i).mono_measure hμ)).1
  have hi : IntervalIntegrable (fisherRate q w e r) volume 0 t :=
    (scoreEnergy_sub_eq_integral_spatialFisher ht h.measurable' hq hu hb).2
  have ha (s) (hs : s ∈ Icc 0 t) :
      fisherRate q w e r =ᵐ[volume.restrict (uIoc 0 s)] fisherRate ρ w e r := by
    rw [uIoc_of_le hs.1]
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) (h.fisher_rate w e r).symm
  refine ⟨fun i => ?_, fun i => ?_, hi.congr_ae (ha t (right_mem_Icc.mpr ht)), ?_⟩
  · rw [memLp_congr_ae (h.score_eq le_rfl w i), h.law le_rfl]
    exact hu i
  · rw [h.law le_rfl]
    exact hb i
  intro s hs
  rw [he s hs, he 0 (left_mem_Icc.mpr ht), intervalIntegral.integral_same, sub_zero]
  exact intervalIntegral.integral_congr_ae_restrict (ha s hs)

end ParticleVersion
end JabinWang
