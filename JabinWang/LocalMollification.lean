import JabinWang.SmoothedMoments

/-!
# Strong local L¹ convergence of the mollifiers

The convolution is an L¹ contraction. Subtracting the norm of the
mollification from the norm of the error gives a sequence controlled
by the original integrable function. Dominated convergence applied to
this difference gives the norm limit. Truncation on the unit enlargement
of a compact set then handles arbitrary locally integrable functions.
-/

namespace JabinWang
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology Pointwise

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
  [FiniteDimensional ℝ G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {f : G → ℝ}

/-- A normalized nonnegative bump is an L¹ contraction. -/
theorem smoothSeq_integral_norm_le (hf : Integrable f μ) (n : ℕ) :
    (∫ z, ‖smoothSeq μ f n z‖ ∂μ) ≤ ∫ z, ‖f z‖ ∂μ := by
  let φ := smallBump G n
  have hw : Integrable (φ.normed μ) μ := φ.integrable_normed
  have hi : Integrable (smoothSeq μ f n) μ := hw.integrable_convolution (lsmul ℝ ℝ) hf
  have hj : Integrable (smoothSeq μ (fun z => ‖f z‖) n) μ :=
    hw.integrable_convolution (lsmul ℝ ℝ) hf.norm
  refine (integral_mono hi.norm hj fun z => ?_).trans_eq ?_
  · unfold smoothSeq mollify
    rw [convolution_def, convolution_def]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only [lsmul_apply, smul_eq_mul]
    rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed y)]
  · unfold smoothSeq mollify
    rw [integral_convolution (lsmul ℝ ℝ) hw hf.norm, φ.integral_normed, lsmul_apply, one_smul]

/-- Strong convergence holds without a common pointwise majorant for the
mollifications themselves. -/
theorem smoothSeq_L1 (hf : Integrable f μ) :
    LpApproximation μ 1 (smoothSeq μ f) f := by
  let u := smoothSeq μ f
  have hu (n : ℕ) : Integrable (u n) μ :=
    ((smallBump G n).integrable_normed (μ := μ)).integrable_convolution (lsmul ℝ ℝ) hf
  refine ⟨fun n => memLp_one_iff_integrable.mpr (hu n), memLp_one_iff_integrable.mpr hf, ?_⟩
  let w := fun n z => ‖u n z - f z‖ - ‖u n z‖
  have ht : Tendsto (fun n => ∫ z, w n z ∂μ) atTop (𝓝 (-∫ z, ‖f z‖ ∂μ)) := by
    rw [← integral_neg]
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => (((hu n).sub hf).norm.sub (hu n).norm).aestronglyMeasurable) hf.norm
    · intro n
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs]
      simpa only [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (u n z - f z) (u n z)
    · filter_upwards [smoothSeq_ae hf.locallyIntegrable] with z hz
      simpa only [sub_self, norm_zero, zero_sub] using ((hz.sub_const (f z)).norm.sub hz.norm)
  have ht' := ht.add_const (∫ z, ‖f z‖ ∂μ)
  rw [neg_add_cancel] at ht'
  have hh : Tendsto (fun n => ∫ z, ‖(u n - f) z‖ ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) ht'
    dsimp only [w, Pi.sub_apply]
    have hi : Integrable (fun z => ‖u n z - f z‖) μ := ((hu n).sub hf).norm
    rw [integral_sub hi (hu n).norm]
    have hn := smoothSeq_integral_norm_le hf n
    dsimp only [u]
    linarith only [hn]
  have ht'' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
  rw [ENNReal.ofReal_zero] at ht''
  refine ht''.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_enorm,
    ofReal_integral_norm_eq_lintegral_enorm ((hu n).sub hf)]

/-- Strong L¹ convergence under measures dominated by Haar measure on
a compact observation set. -/
theorem smoothSeq_L1_on {K : Set G} {ν : Measure G} (hK : IsCompact K)
    (hν : ν ≤ μ.restrict K) (hf : LocallyIntegrable f μ) :
    LpApproximation ν 1 (smoothSeq μ f) f := by
  let S := K + Metric.closedBall 0 1
  have hs : IsCompact S := hK.add (isCompact_closedBall _ _)
  have hi : Integrable (S.indicator f) μ :=
    (hf.integrableOn_isCompact hs).integrable_indicator hs.measurableSet
  have h := smoothSeq_L1 hi
  have hle := hν.trans Measure.restrict_le_self
  have hae : ∀ᵐ z ∂ν, z ∈ K := ae_mono hν (ae_restrict_mem hK.measurableSet)
  have he (n : ℕ) : smoothSeq μ f n =ᵐ[ν] smoothSeq μ (S.indicator f) n :=
    hae.mono fun _ hz => smoothSeq_truncate hz n
  have he' : f =ᵐ[ν] S.indicator f := by
    filter_upwards [hae] with z hz
    refine (indicator_of_mem ?_ _).symm
    simpa only [add_zero] using add_mem_add hz
      (Metric.mem_closedBall_self (x := (0 : G)) zero_le_one)
  refine ⟨fun n => (memLp_congr_ae (he n)).mpr ((h.terms n).mono_measure hle),
    (memLp_congr_ae he').mpr (h.limit.mono_measure hle), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.converges
    (fun _ => zero_le _) fun n => ?_
  rw [eLpNorm_congr_ae ((he n).sub he')]
  exact eLpNorm_mono_measure _ hle

/-- On the torus, the closed cube contains the half-open counting cell. -/
theorem smoothSeq_torus_L1 {d : ℕ} {g : Cell d → ℝ} (hg : LocallyIntegrable g volume) :
    LpApproximation (torusVolume d) 1 (smoothSeq volume g) g :=
  smoothSeq_L1_on (isCompact_univ_pi fun _ => isCompact_Icc)
    (Measure.restrict_mono (pi_mono fun _ _ => Ico_subset_Icc_self) le_rfl) hg

end JabinWang
