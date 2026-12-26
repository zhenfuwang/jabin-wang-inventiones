import JabinWang.SobolevDensity
import JabinWang.SobolevFields
import JabinWang.SobolevIntegrability

/-!
# The reference density directly from the divergence form of equation (2)

For the continuity argument the flux can be merely locally integrable.
Both spatial derivatives in the diffusion term fall on the test. There
is no need to represent the time derivative of the density by a function
or to expand the divergence of the flux into pointwise products.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {J : Fin d → ℝ → Cell d → ℝ} {σ T c M : ℝ}

/-- One spatial component of the action of the transport flux and diffusion.
In (2), J is the density times the sum of the two drift fields. -/
noncomputable def referenceFluxAction (r : ℝ → Cell d → ℝ) (J : Fin d → ℝ → Cell d → ℝ)
    (σ : ℝ) (ψ : Cell d → ℝ) (j : Fin d) (s : ℝ) : ℝ :=
  let v : Cell d := Pi.single j (1 : ℝ)
  let u := fun x => fderiv ℝ ψ x v
  (∫ x, J j s x * u x) + σ * (∫ x, r s x * fderiv ℝ u x v)

/-- The divergence-form equation on the periodic cover, tested with a
compact spatial test and a time test vanishing at the final endpoint. -/
def ReferenceFluxEquation (r : ℝ → Cell d → ℝ) (J : Fin d → ℝ → Cell d → ℝ)
    (σ T : ℝ) : Prop :=
  ∀ ψ : Cell d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η T = 0 →
      (∫ s in (0 : ℝ)..T, ((∫ x, r s x * ψ x) - (∫ x, r 0 x * ψ x)) * deriv η s) =
        -(∫ s in (0 : ℝ)..T, (∑ j, referenceFluxAction r J σ ψ j s) * η s)

theorem ReferenceFluxEquation.testBalance (h : ReferenceFluxEquation r J σ T) (ht : 0 < T)
    (hr : LocallyIntegrable (Function.uncurry r) ((volume.restrict (Icc 0 T)).prod volume))
    (hJ : ∀ j, LocallyIntegrable (Function.uncurry (J j))
      ((volume.restrict (Icc 0 T)).prod volume)) : SpatialTestBalance r T := by
  intro ψ hψ hc
  have hi (j : Fin d) (_ : j ∈ Finset.univ) :
      IntervalIntegrable (referenceFluxAction r J σ ψ j) volume 0 T := by
    let v : Cell d := Pi.single j (1 : ℝ)
    let u := fun x => fderiv ℝ ψ x v
    have hu : ContDiff ℝ ∞ u := (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    have hus : HasCompactSupport u := hc.fderiv_apply ℝ v
    have hd : Continuous (fun x => fderiv ℝ u x v) :=
      (hu.continuous_fderiv (by simp)).clm_apply continuous_const
    have ha := (ReferenceTimeBalance.source_pairing ht.le (hJ j) hu.continuous hus).1
    have hb := (ReferenceTimeBalance.source_pairing ht.le hr hd (hus.fderiv_apply ℝ v)).1
    exact ha.add (hb.const_mul σ)
  refine ⟨fun s => ∫ a in (0 : ℝ)..s, (∑ j, referenceFluxAction r J σ ψ j a),
    (ReferenceTimeBalance.source_pairing ht.le hr hψ.continuous hc).1,
    fun a => ∑ j, referenceFluxAction r J σ ψ j a, ?_, ae_of_all _ fun _ => rfl, h ψ hψ hc⟩
  rw [show (fun a => ∑ j, referenceFluxAction r J σ ψ j a) =
    ∑ j, referenceFluxAction r J σ ψ j by funext a; rw [Finset.sum_apply]]
  exact IntervalIntegrable.sum Finset.univ hi

/-- An integrable total velocity is sufficient for the flux requirement,
since the density has an essential bound on space-time. -/
theorem SobolevSlab.flux_integrable (h : SobolevSlab r P T c M)
    {b : ℝ → Cell d → ℝ}
    (hb : LocallyIntegrable (Function.uncurry b) ((volume.restrict (Icc 0 T)).prod volume)) :
    LocallyIntegrable (fun z : ℝ × Cell d => r z.1 z.2 * b z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod volume) := by
  let G := sobolevGradientBound d M
  have he : ∀ᵐ z ∂(volume.restrict (Icc 0 T)).prod (volume : Measure (Cell d)),
      ‖r z.1 z.2‖ ≤ G := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le h.measurable.norm measurable_const)).mpr
    exact h.spatial.mono fun _ hs => hs.density.essential_bound hs.grad hs.weak.1
  refine (hb.smul G).mono (h.measurable.aestronglyMeasurable.mul hb.aestronglyMeasurable) ?_
  filter_upwards [he] with z hz
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hz.trans (Real.le_norm_self _)) (norm_nonneg _)

/-- The spatial Sobolev hypothesis and the flux equation suffice for a
continuous density and measurable derivatives, independently of the
stronger assumptions needed in the weighted entropy argument. -/
theorem SobolevSlab.ofFlux (h : SobolevSlab r P T c M) (ht : 0 < T) (hM : 0 ≤ M)
    (h₀ : LocallyIntegrable (r 0) volume) (heq : ReferenceFluxEquation r J σ T)
    (hJ : ∀ j, LocallyIntegrable (Function.uncurry (J j))
      ((volume.restrict (Icc 0 T)).prod volume)) :
    ∃ v Q, SobolevFields P Q T M ∧ ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) ∧
      Measurable (Function.uncurry v) ∧ v 0 =ᵐ[volume] r 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T), v s =ᵐ[volume] r s) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T), SpatialDerivatives (v s) (Q s)) ∧
      (∀ s ∈ Icc 0 T, ∀ x y, dist (v s x) (v s y) ≤ d * sobolevGradientBound d M * dist x y) ∧
      (∀ s ∈ Icc 0 T, ∀ b : Fin d → ℤ, Function.Periodic (v s) (fun j => (b j : ℝ))) ∧
      ∀ s ∈ Icc 0 T, (∀ x, c ≤ v s x) ∧ (∫ x, v s x ∂torusVolume d) = 1 := by
  have hi := locallyIntegrable_of_slices h.measurable hM
    (h.spatial.mono fun _ hs => ⟨hs.density.periodic, hs.density.first⟩)
  have hL := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sobolevGradientBound_nonneg d M)
  obtain ⟨v, hv, hvm, hv₀, he, hl, hp, hd⟩ :=
    (heq.testBalance ht hi hJ).continuousDensity ht h₀ hL
      (h.spatial.mono fun _ hs => hs.lipschitz) (h.spatial.mono fun _ hs => hs.density.periodic)
      h.lower h.mass
  obtain ⟨Q, hq, -⟩ := h.fields hM (p := fun _ => True) (ae_of_all _ fun _ => trivial)
  refine ⟨v, Q, hq, hv, hvm, hv₀, he, ?_, hl, hp, hd⟩
  filter_upwards [h.spatial, he, hq.grad_eq, hq.hess_eq] with s hs hs' hgrad hhess
  exact ⟨fun j => (hs.weak.1 j).congr hs' (hgrad j),
    fun k => (hs.weak.2 k).congr (hgrad _) (hhess k)⟩

end JabinWang
