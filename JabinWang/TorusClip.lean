import JabinWang.TorusSobolev
import JabinWang.SmoothClip
import JabinWang.NegativeSobolev

/-!
# Integration by parts for two integrable factors on the torus

If k is the divergence of a bounded field, p has integrable first
derivatives and p k is integrable, the weak pairing agrees with the
ordinary integral. First smooth p at a fixed truncation level. Then
remove the truncation using the integrability of the actual product.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped Topology ContDiff ENNReal

/-- A bounded multiplier may vary with the approximation. -/
theorem LpApproximation.integral_mul_contraction {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g a : ℕ → Ω → ℝ} {f b : Ω → ℝ}
    (h : LpApproximation μ 1 g f) (hm : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb : ∀ n x, |a n x| ≤ 1)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => ∫ x, a n x * g n x ∂μ) atTop (𝓝 (∫ x, b x * f x ∂μ)) := by
  have hi := memLp_one_iff_integrable.mp h.limit
  have ha (n) : MemLp (a n) ∞ μ := memLp_top_of_bound (hm n) 1 (ae_of_all _ (hb n))
  have hv : LpApproximation μ 1 (fun n => a n * (g n - f)) 0 := by
    refine ⟨fun n => memLp_one_iff_integrable.mpr ((memLp_one_iff_integrable.mp
      ((h.terms n).sub h.limit)).mul_of_top_right (ha n)), MemLp.zero, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.converges
      (fun _ => zero_le _) (fun n => ?_)
    rw [sub_zero]
    apply eLpNorm_mono
    intro x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n x)
  have hu : Tendsto (fun n => ∫ x, a n x * f x ∂μ) atTop (𝓝 (∫ x, b x * f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (hm n).mul hi.aestronglyMeasurable) hi.norm
      (fun n => ae_of_all _ fun x => ?_) (ht.mono fun x hx => hx.mul_const _)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n x)
  have hl := hv.integral.add hu
  simp only [Pi.zero_apply, integral_zero, zero_add] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have hj := memLp_one_iff_integrable.mp (hv.terms n)
  have hk : Integrable (fun x => a n x * f x) μ := hi.mul_of_top_right (ha n)
  rw [← integral_add hj hk]
  simp only [Pi.mul_apply, Pi.sub_apply, mul_sub, sub_add_cancel]

variable {d : ℕ} {p g k : Cell d → ℝ} {j : Fin d}

theorem TorusPartial.weak_L1 (hw : TorusPartial p g j)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic p (fun i => (b i : ℝ)))
    (hi : Integrable p (torusVolume d))
    (hg : ∀ b : Fin d → ℤ, Function.Periodic g (fun i => (b i : ℝ)))
    (hj : Integrable g (torusVolume d)) :
    WeakPartial volume p g (Pi.single j 1) := by
  intro ψ hψ hs
  have hd : ContDiff ℝ ∞ (cellPartial j ψ) :=
    (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hc : HasCompactSupport (cellPartial j ψ) := hs.fderiv_apply ℝ _
  change (∫ x, p x * cellPartial j ψ x) = -∫ x, g x * ψ x
  rw [periodized_pairing hd hc p hp hi, periodized_pairing hψ hs g hg hj,
    hw _ (periodized_smooth hψ hs), cellPartial_periodized hψ hs, neg_neg]

private theorem clipped_partial (h : WeakPartial volume p g (Pi.single j 1))
    (hp : LocallyIntegrable p volume) (n m : ℕ) (x : Cell d) :
    cellPartial j (smoothClip n ∘ smoothSeq volume p m) x =
      clipSlope n (smoothSeq volume p m x) * smoothSeq volume g m x := by
  have hd := (smoothClip_deriv n (smoothSeq volume p m x)).comp_hasFDerivAt x
    ((smoothSeq_smooth hp m).differentiable (by simp) x).hasFDerivAt
  rw [cellPartial, hd.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, h.smoothSeq hp]

variable {V G : Fin d → Cell d → ℝ}

private theorem clipped_parts
    (hp : ∀ b : Fin d → ℤ, Function.Periodic p (fun i => (b i : ℝ)))
    (hl : LocallyIntegrable p volume) (hg : ∀ i, LocallyIntegrable (G i) volume)
    (hw : ∀ i, WeakPartial volume p (G i) (Pi.single i 1))
    (hV : ∀ i, MemLp (V i) ∞ (torusVolume d))
    (hk : Integrable k (torusVolume d))
    (he : ∀ φ, PeriodicTest φ → (∫ x, k x * φ x ∂torusVolume d) =
      -(∑ i, ∫ x, V i x * cellPartial i φ x ∂torusVolume d)) (n : ℕ) :
    (∫ x, k x * smoothClip n (p x) ∂torusVolume d) =
      -(∑ i, ∫ x, clipSlope n (p x) * (V i x * G i x) ∂torusVolume d) := by
  have ht : ∀ᵐ x ∂torusVolume d, Tendsto (fun m => smoothSeq volume p m x) atTop
      (𝓝 (p x)) := ae_restrict_of_ae (smoothSeq_ae hl)
  have hs (m) : PeriodicTest (smoothClip n ∘ smoothSeq volume p m) :=
    ⟨(smoothClip_smooth n).comp (smoothSeq_smooth hl m),
      fun b x => congrArg (smoothClip n) (smoothSeq_periodic (μ := volume) (hp b) m x)⟩
  have hL : Tendsto (fun m => ∫ x, k x * smoothClip n (smoothSeq volume p m x) ∂torusVolume d)
      atTop (𝓝 (∫ x, k x * smoothClip n (p x) ∂torusVolume d)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖k x‖ * (n + (1 : ℝ)))
      (fun m => hk.aestronglyMeasurable.mul (hs m).1.continuous.aestronglyMeasurable)
      (hk.norm.mul_const _) (fun m => ae_of_all _ fun x => ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (smoothClip_bound n _) (norm_nonneg _)
    · filter_upwards [ht] with x hx
      exact (((smoothClip_smooth n).continuous.tendsto _).comp hx).const_mul _
  have hR (i) := ((smoothSeq_torus_L1 (hg i)).smul_of_bounded (hV i)).integral_mul_contraction
    (a := fun m x => clipSlope n (smoothSeq volume p m x)) (b := fun x => clipSlope n (p x))
    (fun m => ((clipSlope_continuous n).comp (smoothSeq_smooth hl m).continuous).aestronglyMeasurable)
    (fun _ _ => clipSlope_bound n _) (ht.mono fun _ h => ((clipSlope_continuous n).tendsto _).comp h)
  apply tendsto_nhds_unique hL
  refine (tendsto_finset_sum Finset.univ fun i _ => hR i).neg.congr' (Eventually.of_forall fun m => ?_)
  have hm := he _ (hs m)
  simp only [fun i => clipped_partial (hw i) hl n m, Function.comp_apply] at hm
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, mul_left_comm] using hm.symm

/-- Integration by parts for an L¹ function in negative Sobolev space
against a W¹,¹ density. Only the unregularized product needs to be integrable. -/
theorem torus_L1_parts
    (hp : ∀ b : Fin d → ℤ, Function.Periodic p (fun i => (b i : ℝ)))
    (hi : Integrable p (torusVolume d)) (hg : ∀ i, LocallyIntegrable (G i) volume)
    (hw : ∀ i, WeakPartial volume p (G i) (Pi.single i 1))
    (hV : ∀ i, MemLp (V i) ∞ (torusVolume d))
    (hk : Integrable k (torusVolume d))
    (he : ∀ φ, PeriodicTest φ → (∫ x, k x * φ x ∂torusVolume d) =
      -(∑ i, ∫ x, V i x * cellPartial i φ x ∂torusVolume d))
    (hprod : Integrable (fun x => p x * k x) (torusVolume d)) :
    (∫ x, p x * k x ∂torusVolume d) =
      -(∑ i, ∫ x, V i x * G i x ∂torusVolume d) := by
  have hl := periodic_locallyIntegrable hp hi
  have hL : Tendsto (fun n => ∫ x, k x * smoothClip n (p x) ∂torusVolume d)
      atTop (𝓝 (∫ x, p x * k x ∂torusVolume d)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖p x * k x‖)
      (fun n => hk.aestronglyMeasurable.mul
        ((smoothClip_smooth n).continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable))
      hprod.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · dsimp only
      rw [norm_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (smoothClip_le n _) (norm_nonneg _)
    · rw [mul_comm (p x)]
      exact (tendsto_smoothClip (p x)).const_mul _
  have hR (i) : Tendsto (fun n => ∫ x, clipSlope n (p x) * (V i x * G i x) ∂torusVolume d)
      atTop (𝓝 (∫ x, V i x * G i x ∂torusVolume d)) := by
    have hj : Integrable (fun x => V i x * G i x) (torusVolume d) :=
      (memLp_one_iff_integrable.mp (smoothSeq_torus_L1 (hg i)).limit).mul_of_top_right (hV i)
    refine tendsto_integral_of_dominated_convergence (fun x => ‖V i x * G i x‖)
      (fun n => ((clipSlope_continuous n).comp_aestronglyMeasurable
        hi.aestronglyMeasurable).mul hj.aestronglyMeasurable)
      hj.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (clipSlope_bound n _)
    · simpa only [one_mul] using (tendsto_clipSlope (p x)).mul_const (V i x * G i x)
  exact tendsto_nhds_unique_of_eventuallyEq hL (tendsto_finset_sum Finset.univ fun i _ =>
    hR i).neg (Eventually.of_forall (clipped_parts hp hl hg hw hV hk he))

end JabinWang
