import JabinWang.MovingBalance

/-!
# Drift integrability for a moving configuration test

The time and spatial derivatives of a smooth test are bounded on the
closed time slab and the closed product of unit cells. The bounded
kernel potentials and the score of the particle law therefore suffice
to integrate the distributional interaction in time.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {t : ℝ}
  {φ : ℝ × (Fin N → Cell d) → ℝ}

/-- Smooth joint configuration tests with time dependence. -/
structure MovingConfiguration (φ : ℝ × (Fin N → Cell d) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  periodic : ∀ q (a : Fin N → Fin d → ℤ),
    Function.Periodic (fun x => φ (q, x)) (fun i j => (a i j : ℝ))

theorem MovingConfiguration.slice (h : MovingConfiguration φ) (s) :
    JointPeriodicTest (fun x => φ (s, x)) :=
  joint_of_periodic (h.smooth.comp (contDiff_const.prodMk contDiff_id)) (h.periodic s)

theorem MovingConfiguration.time (h : MovingConfiguration φ) :
    Continuous (fun z : ℝ × (Fin N → Cell d) => deriv (fun q => φ (q, z.2)) z.1) := by
  have he (z : ℝ × (Fin N → Cell d)) :
      deriv (fun q => φ (q, z.2)) z.1 = fderiv ℝ φ z (1, 0) := by
    have hd : HasDerivAt (fun q => (q, z.2)) (1, 0) z.1 :=
      (hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _)
    exact ((h.smooth.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hd).deriv
  simp_rw [he]
  exact (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem smooth_moving_partial (h : ContDiff ℝ ∞ φ) (i : Fin N) (j : Fin d) :
    ContDiff ℝ ∞ (fun z : ℝ × (Fin N → Cell d) =>
      jointPartial i j (fun x => φ (z.1, x)) z.2) := by
  have he (z : ℝ × (Fin N → Cell d)) :
      jointPartial i j (fun x => φ (z.1, x)) z.2 =
        fderiv ℝ φ z (0, Pi.single i (Pi.single j 1)) := by
    have hf := ((h.differentiable (by simp) z).hasFDerivAt.comp z.2
      ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
    unfold jointPartial
    rw [show fderiv ℝ (fun x => φ (z.1, x)) z.2 = _ from hf]
    simp
  simp_rw [he]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem MovingConfiguration.laplacian (h : MovingConfiguration φ) :
    Continuous (fun z : ℝ × (Fin N → Cell d) => jointLaplacian (fun x => φ (z.1, x)) z.2) :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (smooth_moving_partial (smooth_moving_partial h.smooth i j) i j).continuous

/-- Compact containment for the space-time particle law. -/
theorem continuous_particle_top {g : ℝ × (Fin N → Cell d) → ℝ} (hg : Continuous g) :
    MemLp g ⊤ (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t) |>.prod
    (isCompact_Icc (a := (0 : Fin N → Cell d)) (b := 1))).exists_bound_of_continuousOn
      hg.continuousOn
  have hc : ∀ᵐ x ∂torusVolume d, x ∈ Icc (0 : Cell d) 1 := by
    unfold torusVolume
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      with x hx
    exact ⟨fun j => (hx j (mem_univ _)).1, fun j => (hx j (mem_univ _)).2.le⟩
  have ha : ∀ᵐ x ∂m, ∀ i, x i ∈ Icc (0 : Cell d) 1 := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae hc
  have hb : ∀ᵐ z ∂particleLaw m ρ t, ∀ i, z.2 i ∈ Icc (0 : Cell d) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae ha)
  refine memLp_top_of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [particleLaw_time m ρ t, hb] with z ht hz
  exact hC z ⟨ht, fun i => (hz i).1, fun i => (hz i).2⟩

private theorem family_integral (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ q x, 0 ≤ ρ q x) (ht : 0 ≤ t)
    {f : ℝ → ℝ × (Fin N → Cell d) → ℝ}
    (hi : Integrable (fun z => f z.1 z) (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)) :
    IntervalIntegrable (fun s => ∫ z, f s z ∂particleSlice ρ s) volume 0 t := by
  refine (intervalIntegrable_particleSlice hm hp ht hi).congr ?_
  intro s _
  refine integral_congr_ae ?_
  filter_upwards [particleSlice_time ρ s] with z hz
  exact congrArg (fun q => f q z) hz

private theorem sum_intervals {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume 0 t) :
    IntervalIntegrable (fun s => ∑ i, f i s) volume 0 t := by
  rw [show (fun s => ∑ i, f i s) = ∑ i, f i by funext s; rw [Finset.sum_apply]]
  exact IntervalIntegrable.sum Finset.univ fun i _ => h i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K : ℝ} {F : Cell d → E} {e : Fin d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

/-- The decomposed drift is integrable up to each good time, uniformly
in the choice of a smooth moving configuration test. -/
theorem MovingConfiguration.drift (h : MovingConfiguration φ) (ht : 0 ≤ t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hF : ∀ i : Fin N, Integrable (fun z => F (z.2 i))
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t))
    (hu : ∀ i, MemLp (densityScore ρ w i) 2
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ t)) :
    IntervalIntegrable (fun s => uncenteredConfiguration ρ w e F W U (fun x => φ (s, x)) s)
      volume 0 t := by
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ t
  haveI : IsFiniteMeasure μ := particleLaw_finite hm hp hmass
  let T := fun s => configurationTest e (fun x => φ (s, x))
  let v := fun i z => (T z.1).grad i z
  let H := fun i k z => (torusTests N e).hessian (T z.1) i k z
  have hv (i : Fin N) : MemLp (v i) ⊤ μ :=
    sum_memLp_top (g := fun j z => jointPartial i j (fun x => φ (z.1, x)) z.2)
      (fun j => continuous_particle_top (smooth_moving_partial h.smooth i j).continuous)
  have hH (i k) : Integrable (weightedTestDerivative e (densityScore ρ w) v H i k) μ := by
    let j := finProdFinEquiv.symm k
    have ha := ((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j.2)
    have hb := (hv i).inner_const (𝕜 := ℝ) (e j.1)
    refine (ha.mul_of_top_left hb).add ?_
    have hH' : Continuous (H i k) := by
      simp only [H, T, fun s => configuration_hessian he (h.slice s)]
      exact (smooth_moving_partial (smooth_moving_partial h.smooth i j.1) i j.2).continuous
    exact continuous_particle_integrable hH'
  unfold uncenteredConfiguration uncenteredDrift
  refine sum_intervals fun i => IntervalIntegrable.sub (IntervalIntegrable.add ?_
    (sum_intervals fun j => ?_)) (sum_intervals fun k => ?_)
  · exact family_integral hm hp ht (integrable_inner_of_top (hF i) (hv i))
  · exact family_integral hm hp ht
      ((((hv i).inner_const (𝕜 := ℝ) (e j)).integrable le_top).mul_of_top_left
        (particleRow_memLp (hk.vector_meas j) (hk.vector_bound j) i))
  · exact family_integral hm hp ht ((hH i k).mul_of_top_left
      (particleRow_memLp (hk.matrix_meas _ _) (hk.matrix_bound _ _) i))

end JabinWang
