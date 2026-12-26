import JabinWang.MeanVelocity
import JabinWang.Theorem1Sobolev

/-!
# Bounds for reference transport and the lifted drift

The bounded external field and the convolution estimates control the
velocity on almost every spatial slice. The same bound transfers along
each time-position marginal of the particle law.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K t c M D s : ℝ}
  {P : ℝ → InteractionFields (Cell d) d} {r : ℝ → Cell d → ℝ}
  {R : ReferenceEquation (Cell d) E} {F : Cell d → E}

/-- The first-order and divergence terms in the reference PDE are
essentially bounded under the Sobolev and kernel assumptions. -/
theorem KernelSplit.bounded_transport (hk : KernelSplit κ W U K) (he : Orthonormal ℝ e)
    (hr : SobolevSlab r P t c M) (hM : 0 ≤ M)
    (hm : ∀ᵐ q ∂volume.restrict (Icc 0 t),
      R.drift q = fun x => F x + meanVelocity W U r P e q x)
    (hd : ∀ᵐ q ∂volume.restrict (Icc 0 t), R.divMean q = meanDivergence U P q)
    (hF : ∃ B : ℝ, ∀ᵐ x ∂volume, ‖F x‖ ≤ B)
    (hf : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D) :
    ∃ B : ℝ, ∀ᵐ q ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂volume,
      |referenceTransport r P R e q x| ≤ B := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hk.bounded_mean he hr hM
  obtain ⟨C, hC⟩ := hr.bounded_density_grad hM
  refine ⟨(∑ _ : Fin d, (A + B) * C) + C * (D + B), ?_⟩
  filter_upwards [hm, hd, hB, hC, ae_restrict_mem measurableSet_Icc] with q hq hdq hBq hCq hqt
  filter_upwards [hA, hCq] with x hx hCx
  have hv : ‖R.drift q x‖ ≤ A + B := by
    rw [hq]
    exact (norm_add_le _ _).trans (add_le_add hx (hBq x).1)
  have hdiv : |R.divF q x + R.divMean q x| ≤ D + B := by
    rw [hdq]
    exact (abs_add_le _ _).trans (add_le_add (hf q hqt x) (hBq x).2)
  unfold referenceTransport
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hj : |⟪R.drift q x, e j⟫| ≤ A + B := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rwa [he.norm_eq_one j, mul_one]
    rw [abs_mul]
    exact mul_le_mul hj (hCx.2 j) (abs_nonneg _) ((norm_nonneg _).trans hv)
  · rw [abs_mul]
    exact mul_le_mul hCx.1 hdiv (abs_nonneg _) ((abs_nonneg _).trans hCx.1)

/-- The drift belongs to the weighted square-integrable space of each
particle, at every endpoint with finite space-time mass. -/
theorem KernelSplit.lift_memLp (hk : KernelSplit κ W U K) (he : Orthonormal ℝ e)
    (hr : SobolevSlab r P t c M) (hM : 0 ≤ M)
    (hm : ∀ᵐ q ∂volume.restrict (Icc 0 t),
      R.drift q = fun x => F x + meanVelocity W U r P e q x)
    (hF : ∃ B : ℝ, ∀ᵐ x ∂volume, ‖F x‖ ≤ B)
    (hmeas : StronglyMeasurable (Function.uncurry R.drift))
    (ρ : ℝ → (Fin N → Cell d) → ℝ) (hs : s ∈ Icc 0 t)
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)] (i : Fin N) :
    MemLp (R.lift i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hk.bounded_mean he hr hM
  have hb : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)),
      ‖R.drift z.1 z.2‖ ≤ A + B := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hmeas.norm.measurable measurable_const)).mpr
    filter_upwards [hm, hB] with q hq hBq
    filter_upwards [hA] with x hx
    change ‖R.drift q x‖ ≤ A + B
    rw [hq]
    exact (norm_add_le _ _).trans (add_le_add hx (hBq x).1)
  have hπ : Measurable (timePosition (X := Cell d) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact MemLp.of_bound (hmeas.comp_measurable hπ).aestronglyMeasurable (A + B)
    ((particleLaw_ae_timePosition ρ hs hb).mono fun _ hz => hz i)

end JabinWang
