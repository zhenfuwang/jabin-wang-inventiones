import JabinWang.TangentField
import JabinWang.TangentDynamics

/-!
# The external current for integrable tangential fields
-/

namespace JabinWang

open MeasureTheory Set Existence Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {N d : ℕ} {κ τ : KernelDistribution d} {ρ : ℝ → Config N d → ℝ}
  {p : Config N d → ℝ} {T s σ : ℝ} {φ : SpaceTime N d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {w : Fin N → SpaceTime N d → E}

variable (h : UniformCoordinates ρ s) (hs : 0 ≤ s)
  (hm : Measurable (Function.uncurry ρ)) (hp : ∀ t x, 0 ≤ ρ t x)
  (hn : ∀ t ∈ Icc 0 s, (∫ x, ρ t x ∂base N d) = 1)
  (hF : BoundedDivergence F f e) (hg : MovingConfiguration φ)
  (ha : ∀ᵐ t ∂volume.restrict (Icc 0 s), TangentField F e (ρ t))

include hs hm hp hn hF hg ha in
private theorem regularized_current (i : Fin N) (n : ℕ) :
    let μ := particleLaw (base N d) ρ s
    (∑ j, ∫ z, dx i j φ z * regularizedField F e n j (z.2 i) ∂μ) =
      -(∫ z, φ z * smoothSeq volume f n (z.2 i) ∂μ) := by
  intro μ
  haveI := particleLaw_finite hm hp hn
  have hd := smoothSeq_smooth (periodic_locallyIntegrable hF.div_periodic
    (hF.div_mem.integrable le_top)) n
  have hu : Integrable (fun z => φ z * smoothSeq volume f n (z.2 i)) μ :=
    continuous_particle_integrable (hg.smooth.continuous.mul
      (hd.continuous.comp (by fun_prop)))
  have hi (j : Fin d) : Integrable (fun z => dx i j φ z * regularizedField F e n j (z.2 i)) μ :=
    continuous_particle_integrable ((dx_moving hg i j).smooth.continuous.mul
      ((hF.regularized_test n j).1.continuous.comp (by fun_prop)))
  have hv (j : Fin d) := particleLaw_integral hs hm hp (hi j)
  unfold μ
  simp only [fun j => (hv j).1, (particleLaw_integral hs hm hp hu).1]
  rw [← intervalIntegral.integral_finset_sum (s := Finset.univ) (fun j _ => (hv j).2),
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hs,restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t ht hmem
  exact ht.parts hF (integrable_of_integral_eq_one (hn t hmem)) (hg.slice t) i n

include h hs hm hp hn hF hg ha

/-- A single application of integration by parts against the weak law.
The one-particle projection gives strong L¹ convergence of both the
velocity components and the divergence. -/
theorem UniformCoordinates.current (i : Fin N) :
    let μ := particleLaw (base N d) ρ s
    let J := fun z : SpaceTime N d => ⟪F (z.2 i), (movingTest e φ).grad i z⟫
    Integrable J μ ∧ (∫ z, J z ∂μ) = -(∫ z, φ z * f (z.2 i) ∂μ) := by
  intro μ J
  have hc := h.projection hs hm hp hn i
  have hu := (smoothSeq_torus_L1 (periodic_locallyIntegrable hF.div_periodic
    (hF.div_mem.integrable le_top))).pullback_scaled ENNReal.ofReal_ne_top hc
  have hv (j) := ((hF.regularized_approximation j).pullback_scaled ENNReal.ofReal_ne_top hc
    ).smul_of_bounded (continuous_particle_top (dx_moving hg i j).smooth.continuous)
  have ht := hu.smul_of_bounded (continuous_particle_top hg.smooth.continuous)
  have hi (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun z => dx i j φ z * fieldComponent F e j (z.2 i)) μ :=
    memLp_one_iff_integrable.mp (hv j).limit
  have he : J = fun z => ∑ j, dx i j φ z * fieldComponent F e j (z.2 i) := by
    funext z
    simp only [J, movingTest, configurationTest, inner_sum, real_inner_smul_right,
      dx, jointPartial, fieldComponent]
  rw [he, integral_finset_sum _ hi]
  refine ⟨integrable_finset_sum _ hi, tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finset_sum _ fun j _ => (hv j).integral) ht.integral.neg ?_⟩
  exact Eventually.of_forall fun n => regularized_current hs hm hp hn hF hg ha i n

omit hF hg ha in
theorem UniformCoordinates.nullCurrent (hd : BoundedDivergence F 0 e)
    (ht : ∀ᵐ t ∂volume.restrict (Icc 0 s), TangentField F e (ρ t)) :
    NullCurrent ρ e F s := by
  intro g hg'
  have hv (i : Fin N) := h.current hs hm hp hn hd hg' ht i
  have hi (i : Fin N) (_ : i ∈ Finset.univ) := (hv i).1
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi]
  exact Finset.sum_eq_zero fun i _ => by simpa using (hv i).2

omit hF hg ha hs [InnerProductSpace ℝ E] in
/-- Positive observation time preserves exactly the integrability class
of a spatial field, including essential boundedness. -/
theorem UniformCoordinates.memLp_lift_iff {q : ℝ≥0∞} (ht : 0 < s)
    (hG : StronglyMeasurable F) (i : Fin N) :
    MemLp (fun z => F (z.2 i)) q (particleLaw (base N d) ρ s) ↔ MemLp F q (torusVolume d) := by
  have hc := h.projection ht.le hm hp hn i
  have hi : (ENNReal.ofReal s) ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hk : MemLp (fun z => F (z.2 i)) q (particleLaw (base N d) ρ s) ↔
      MemLp F q (ENNReal.ofReal s • torusVolume d) := by
    rw [← hc.map_eq, memLp_map_measure_iff hG.aestronglyMeasurable hc.aemeasurable]
    rfl
  rw [hk]
  refine ⟨fun hf => ?_, fun hf => hf.smul_measure ENNReal.ofReal_ne_top⟩
  simpa only [smul_smul, ENNReal.inv_mul_cancel hi ENNReal.ofReal_ne_top, one_smul] using
    hf.smul_measure (ENNReal.inv_ne_top.mpr hi)

end JabinWang
