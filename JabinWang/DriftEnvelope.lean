import JabinWang.MaterialEquation
import JabinWang.ExternalTests

/-!
# Integrable bounds for the reference drift

The drift is dominated by the norm of the external field plus a
constant from the mean velocity estimate. Periodic drift tests provide
integrability under Lebesgue measure and under particle marginals.
Recovering the time derivative from the material equation therefore
requires only a local L¹ estimate in space.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A common spatial upper bound on the reference drift, integrable
locally on the cover and along each particle up to almost every time. -/
structure DriftEnvelope (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (R : ReferenceEquation (Cell d) E) (t : ℝ) (b : Cell d → ℝ) : Prop where
  measurable : Measurable b
  local_bound : LocallyIntegrable b volume
  bound : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ x, ‖R.drift s x‖ ≤ b x
  particle : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N,
    Integrable (fun z => b (z.2 i)) (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {R : ReferenceEquation (Cell d) E}
  {P Q : ℝ → InteractionFields (Cell d) d} {r a : ℝ → Cell d → ℝ}
  {σ t K M c D : ℝ} {e : Fin d → E} {b : Cell d → ℝ}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {F : Cell d → E} {f : Cell d → ℝ}

/-- The external field need only give integrable pairings in the weak
equations. The mean velocity contributes a spatial constant. -/
theorem KernelSplit.driftEnvelope (hk : KernelSplit κ W U K) (he : Orthonormal ℝ e)
    (hspan : ∀ v : E, v = ∑ j, ⟪v, e j⟫ • e j) (hF : ExternalField F f e D)
    (hr : SobolevSlab r P t c M) (hM : 0 ≤ M)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (hcell : ExternalTests (torusVolume d) id F e)
    (htest : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N,
      ExternalTests (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) (fun z => z.2 i) F e) :
    ∃ b, DriftEnvelope ρ (singularReference F f D W U r a P e) t b := by
  obtain ⟨C, hC⟩ := hk.bounded_mean he hr hM
  have hn := norm_le_sum_abs_inner_of_expansion he hspan
  refine ⟨fun x => ‖F x‖ + C, hF.measurable.norm.measurable.add measurable_const,
    (hF.locallyIntegrable_norm hcell hn).add (locallyIntegrable_const C), ?_, ?_⟩
  · filter_upwards [hC] with s hs
    exact fun x => (norm_add_le _ _).trans (add_le_add le_rfl (hs x).1)
  · filter_upwards [htest, ae_restrict_mem measurableSet_Icc] with s hs hst
    haveI : IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) :=
      particleLaw_finite hm hp (fun q hq => hmass q (Icc_subset_Icc_right hst.2 hq))
    intro i
    exact ((hs i).integrable_norm ((measurable_pi_apply i).comp measurable_snd)
      hF.measurable hn).add (integrable_const C)

omit [InnerProductSpace ℝ E] in
/-- Integrability of the spatial bound on compact subsets of the slab. -/
theorem DriftEnvelope.local_snd (h : DriftEnvelope ρ R t b) :
    LocallyIntegrable (fun z : ℝ × Cell d => b z.2)
      ((volume.restrict (Icc 0 t)).prod volume) := by
  refine locallyIntegrable_iff.mpr fun S hS => ?_
  have hi := h.local_bound.integrableOn_isCompact (hS.image continuous_snd)
  refine IntegrableOn.mono_set (s := S) (t := univ ×ˢ (Prod.snd '' S)) ?_
    (fun z hz => ⟨mem_univ _, mem_image_of_mem Prod.snd hz⟩)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  exact Integrable.comp_snd hi _

/-- The material derivative is controlled by the spatial Hessian. The
first-order term is locally integrable by the drift bound and the
uniform estimate for each component of the gradient. -/
theorem DriftEnvelope.time_integrable (h : DriftEnvelope ρ R t b)
    (hdt : Measurable (Function.uncurry R.dt))
    (hdrift : StronglyMeasurable (Function.uncurry R.drift))
    (he : Orthonormal ℝ e) (hQ : SobolevFields P Q t M) (hM : 0 ≤ M)
    (heq : SlabEquation r Q (materialEquation Q e R) e σ t) :
    LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume) := by
  let μ := (volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d))
  let G := sobolevGradientBound d M
  let V := fun z : ℝ × Cell d => ∑ j, ⟪R.drift z.1 z.2, e j⟫ * (Q z.1).grad j z.2
  obtain ⟨B, hB⟩ := heq.timeGrowth
  have hm := materialEquation_time_measurable (e := e) hdt hdrift hQ.grad
  have hi := locallyIntegrable_of_timeGrowth hm hQ.hess hQ.periodic hM
    (ae_of_all _ fun s => hQ.hessian_bound s) hB
  have hVm : Measurable V := Finset.measurable_sum Finset.univ fun j _ =>
    (hdrift.inner (stronglyMeasurable_const (b := e j))).measurable.mul (hQ.grad j)
  have hb : ∀ᵐ z ∂μ, ∀ x, ‖R.drift z.1 x‖ ≤ b x :=
    Measure.quasiMeasurePreserving_fst.ae h.bound
  have hV : LocallyIntegrable V μ := by
    refine (h.local_snd.smul ((d : ℝ) * G)).mono hVm.aestronglyMeasurable ?_
    filter_upwards [hb] with z hz
    refine (norm_sum_le _ _).trans ?_
    have hterm (j : Fin d) :
        ‖⟪R.drift z.1 z.2, e j⟫ * (Q z.1).grad j z.2‖ ≤ b z.2 * G := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hh := abs_real_inner_le_norm (R.drift z.1 z.2) (e j)
      rw [he.norm_eq_one, mul_one] at hh
      exact mul_le_mul (hh.trans (hz _)) (hQ.gradient_bound _ _ _)
        (abs_nonneg _) ((norm_nonneg _).trans (hz _))
    refine (Finset.sum_le_sum (fun j _ => hterm j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_of_eq (by ring)) (Real.le_norm_self _)
  have hdiff : Function.uncurry (materialEquation Q e R).dt - V = Function.uncurry R.dt := by
    ext z
    simp [materialEquation, V, Function.uncurry]
  exact hdiff ▸ hi.sub hV

end JabinWang
