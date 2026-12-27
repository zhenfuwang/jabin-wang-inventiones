import Checks.MovingLog

/-!
# Exact entropy dissipation for moving densities

First integrate the time derivative at each configuration, using the
unclamped smooth expression at the endpoints. Then disintegrate in
the other order and apply the logarithmic test on each time slice.
-/

namespace JabinWang.Checks.MovingDensity
open MeasureTheory Set Finset

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p : ℝ → (Fin N → Cell d) → ℝ} {t s σ : ℝ}

noncomputable def production (p : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ)
    (z : ℝ × (Fin N → Cell d)) :=
  deriv (fun q => p q z.2) z.1 * (1 + Real.log (law p t z.1 z.2))

theorem production_continuous (h : MovingDensity p t) (ht : 0 ≤ t) :
    Continuous (production p t) :=
  h.time_continuous.mul (continuous_const.add
    (h.continuous.log (fun z => ((h.density ht z.1).positive z.2).ne')))

theorem entropy_change (h : MovingDensity p t) (hs : s ∈ Icc 0 t) :
    (∫ z, production p t z ∂(volume.restrict (Ioc 0 s)).prod (jointVolume N d)) =
      logPairing (jointVolume N d) (law p t s) (law p t s) -
        logPairing (jointVolume N d) (law p t 0) (law p t 0) := by
  have ht := hs.1.trans hs.2
  have hc := h.production_continuous ht
  rw [integral_prod_symm _ (integrable_time_cell hc s), logPairing, logPairing,
    ← integral_sub (h.density ht s).entropy (h.density ht 0).entropy]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le hs.1, law_eq p hs, law_eq p (left_mem_Icc.mpr ht)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun q => p q x * Real.log (p q x)) ?_
    ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  intro q hq
  rw [uIcc_of_le hs.1] at hq
  have hqt : q ∈ Icc 0 t := ⟨hq.1, hq.2.trans hs.2⟩
  have hp := ((h.slice _ hqt).positive x).ne'
  have hd := h.time_deriv x q
  convert hd.mul (hd.log hp) using 1
  simp only [production, law_eq p hqt]
  field_simp
  ring

theorem entropy_identity (h : MovingDensity p t) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (heq : StrongParticleEquation p F f e σ t)
    (hs : s ∈ Icc 0 t) :
    let m := jointVolume N d
    logPairing m (law p t s) (law p t s) +
        σ * (∑ i, ∫ z, ‖gradient p e t i z‖ ^ 2 / law p t z.1 z.2
          ∂(volume.restrict (Ioc 0 s)).prod m) =
      logPairing m (law p t 0) (law p t 0) -
        (∫ z, liftSum N (fun _ => f) z ∂particleLaw m (law p t) s) := by
  intro m
  have ht := hs.1.trans hs.2
  let μ := volume.restrict (Ioc (0 : ℝ) s)
  let A := fun z : ℝ × (Fin N → Cell d) => jointDiv f z.2 * law p t z.1 z.2
  let B := fun i z => ‖gradient p e t i z‖ ^ 2 / law p t z.1 z.2
  have ha : Integrable A (μ.prod m) :=
    ((joint_div_integrable hF N).comp_snd μ).mul_of_top_left (time_cell_top h.continuous s)
  have hb (i) (_ : i ∈ Finset.univ) : Integrable (B i) (μ.prod m) := (h.fisher ht e s).fisher i
  have hd : (∫ z, liftSum N (fun _ => f) z ∂particleLaw m (law p t) s) =
      ∫ z, A z ∂μ.prod m := by
    have hm : Measurable (fun z : ℝ × (Fin N → Cell d) => law p t z.1 z.2) :=
      h.continuous.measurable
    have hp (q x) := ((h.density ht q).positive x).le
    rw [particleLaw, integral_withDensity_eq_integral_toReal_smul
      hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [A, μ, ENNReal.toReal_ofReal (hp _ _), smul_eq_mul, jointDiv, liftSum, mul_comm]
  have hx : (∫ z, production p t z ∂μ.prod m) =
      -(∫ z, A z ∂μ.prod m) - σ * ∑ i, ∫ z, B i z ∂μ.prod m := by
    rw [integral_prod _ (integrable_time_cell (h.production_continuous ht) s),
      integral_prod _ ha]
    simp_rw [fun i => integral_prod _ (hb i (Finset.mem_univ i))]
    have hai : Integrable (fun q => -(∫ x, A (q, x) ∂m)) μ := ha.integral_prod_left.neg
    rw [← integral_finset_sum _ (fun i hi => (hb i hi).integral_prod_left),
      ← integral_neg, ← integral_const_mul, ← integral_sub hai
        ((integrable_finset_sum _ (fun i hi => (hb i hi).integral_prod_left)).const_mul σ)]
    refine integral_congr_ae ?_
    have haeq := ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) (le_refl volume)) heq
    filter_upwards [ae_restrict_mem measurableSet_Ioc, haeq] with q hq heq'
    exact h.tested_log he hF heq' ⟨hq.1.le, hq.2.trans hs.2⟩
  rw [hd]
  have hc := (h.entropy_change hs).symm.trans hx
  change logPairing m (law p t s) (law p t s) + σ * (∑ i, ∫ z, B i z ∂μ.prod m) = _
  linear_combination hc

theorem interior (h : MovingDensity p t) (ht : 0 ≤ t) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (heq : StrongParticleEquation p F f e σ t) :
    InteriorEntropySolution (law p t) (gradient p e t) e F f 0 σ t := by
  refine ⟨h.continuous.measurable, fun s x => ((h.density ht s).positive x).le,
    fun s _ => (h.density ht s).mass, (h.density ht 0).entropy,
    ae_of_all _ fun s => (h.density ht s).entropy, ae_of_all _ (h.jointGradient ht he),
    ae_of_all _ (h.fisher ht e), h.current hF, h.equation ht hF heq, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  dsimp only [KernelDissipation]
  rw [DivergenceFreeKernel.zero.particle_divergence, sub_zero]
  exact (h.entropy_identity he hF heq hs).le

theorem solution (h : MovingDensity p t) (ht : 0 < t) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hF : BoundedDivergence F f e)
    (heq : StrongParticleEquation p F f e σ t) :
    EntropySolution (law p t) e F f 0 σ t :=
  ⟨_, ((h.interior ht.le e.orthonormal hF heq).weak ht.le).compact ht hσ e
    NegSobolev.zero DivergenceFreeKernel.zero.div_mem hF.measurable⟩

end JabinWang.Checks.MovingDensity
