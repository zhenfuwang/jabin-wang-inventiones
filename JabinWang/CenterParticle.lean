import JabinWang.Centering
import JabinWang.RowApproximation
import JabinWang.UncenteredSolution

/-!
# The centered and uncentered particle equations

Use the full gradient on individual time slices and the coordinate
identity on time intervals. Both give the same cancellation, even
though the exceptional sets for the two test families can differ.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {σN t : ℝ}
  {κ : KernelDistribution d} {r v a : ℝ → Cell d → ℝ}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {K c M D : ℝ}

/-- Equality of the actions on tests of all particle positions. The
integration by parts is performed on the spatial law at the given time. -/
theorem UncenteredEntropySolution.configuration_eq
    (h : UncenteredEntropySolution ρ w e F f W U σN t)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hF : ExternalField F f e D) (hk : KernelSplit κ W U K)
    (hc : 0 < c) (hr : SobolevSlab r P t c M)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hW : ∀ q, (P q).V = translatedMatrix W)
    (hU : ∀ q, (P q).U = fun j x y => U j (x - y))
    (hR : ∀ q x, R.drift q x = F x + meanVelocity W U r P e q x) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ φ, JointPeriodicTest φ →
      configurationDrift ρ r P e w R φ s = uncenteredConfiguration ρ w e F W U φ s := by
  have hf := h.fisherGradient he
  have hj := jointScore_particleSlice h.measurable h.nonneg hf h.gradient
  have hi := external_particleSlice h.measurable hF.measurable hn
    (h.current.tests h.measurable h.nonneg)
  filter_upwards [hr.spatial, hr.lower, ae_restrict_mem measurableSet_Icc,
    densityScore_particleSlice h.measurable h.nonneg hf, hj, hi] with s hs hl hst hu hw hfi
  intro φ hφ
  haveI := particleSlice_finite (h.nonneg s) (h.mass s hst)
  have hq := particleSlice_time ρ s
  have href : RowReference (particleSlice ρ s) r P M := by
    refine ⟨hr.measurable, hg, ?_, ?_⟩
    · filter_upwards [hq] with z hz
      rw [hz]
      exact hs
    · filter_upwards [hq] with z hz
      rw [hz]
      exact hl.mono fun _ hx => hc.le.trans hx
  obtain ⟨hv, hH, htest⟩ := hw.weightedTests hu he hq hφ
  exact href.centering (R := R) (T := configurationTest e φ) hk hW hU hR hfi
    (hs.sliceApproximation hq) hv hH htest

/-- Equality on moving sums of one-particle tests. Smooth approximations
of the translated density are taken jointly in time and space here. -/
theorem UncenteredEntropySolution.moving_eq
    (h : UncenteredEntropySolution ρ w e F f W U σN t)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hF : ExternalField F f e D) (hk : KernelSplit κ W U K)
    (hc : 0 < c) (hr : SobolevSlab r P t c M)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2))
    (hW : ∀ q, (P q).V = translatedMatrix W)
    (hU : ∀ q, (P q).U = fun j x y => U j (x - y))
    (hR : ∀ q x, R.drift q x = F x + meanVelocity W U r P e q x)
    (ht : 0 < t) (hv : SobolevReference r v P Q R t c M)
    (hi : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ φ, (torusTests N e).admissible φ →
      particleDrift (torusVolume d) ρ r P e (densityScore ρ w) R (torusTests N e) s φ =
      uncenteredDrift (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)
        F W U e (densityScore ρ w) φ := by
  filter_upwards [h.fisherGradient he, h.current.integrable_field h.measurable h.nonneg hF.measurable hn,
    ae_restrict_mem measurableSet_Icc] with s hs hfi hst
  intro φ hφ
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  haveI : IsFiniteMeasure (particleLaw m ρ s) := particleLaw_finite h.measurable h.nonneg
    (fun q hq => h.mass q (Icc_subset_Icc_right hst.2 hq))
  have href : RowReference (particleLaw m ρ s) r P M := by
    refine ⟨hr.measurable, hg, ?_, ?_⟩
    · exact particleLaw_ae_first (p := fun q => SpatialSobolev (r q) (P q) M) ρ hst hr.spatial
    · exact particleLaw_ae_first (p := fun q => ∀ᵐ x ∂volume, 0 ≤ r q x) ρ hst
        (hr.lower.mono fun _ hl => hl.mono fun _ hx => hc.le.trans hx)
  obtain ⟨hu, hw⟩ := hs.score h.measurable h.nonneg
  obtain ⟨hg', hH, htest⟩ := hw.weightedTests hu he (particleLaw_time m ρ s) hφ
  exact href.centering (R := R) (T := φ) hk hW hU hR hfi
    (hv.rowApproximation ht hst hr.measurable hg hi) hg' hH htest

end JabinWang
