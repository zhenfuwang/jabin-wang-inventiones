import Checks.VanishingHeat

/-!
# Time dependence of the viscosity term of (16)

This tests the interpretation in which the displayed parameters of
(16) are uniform in the time horizon. With zero interaction and zero
limiting diffusivity, the normalized initial entropy and the stationary
reference are independent of the horizon. No constant valid for all
horizons can give the printed bound, even almost everywhere in time.
-/

namespace JabinWang.Checks.VanishingHeat
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

theorem initial_finite : absoluteKL (torusVolume 2) (heatProfile 1 0) ≠ ∞ := by
  have hr := heat_reference zero_lt_one 0
  have hp (x) : 0 < heatProfile 1 0 x := lt_of_lt_of_le (by norm_num) (hr.lower 0 (by simp) x)
  have ht := hr.slice 0
  have hlog : PeriodicTest (fun x => heatProfile 1 0 x * log (heatProfile 1 0 x)) :=
    ⟨ht.1.mul (ht.1.log fun x => (hp x).ne'), fun b x => by simp only [ht.2 b x]⟩
  exact (absoluteKL_formula (ae_of_all _ fun x => (hp x).le) (hr.mass 0 (by simp))).1.mpr
    hlog.integrable

/-- The right side of (16) at K = 0, σ = 0 and σ_N = 1/N. -/
noncomputable def comparison (N : ℕ) (t M : ℝ) : ℝ≥0∞ :=
  particleKL (torusVolume 2) (heatParticles N (1 / N) t 0) (heatProfile 0 0) +
    ENNReal.ofReal (1 / (N : ℝ) + M * |0 - 1 / (N : ℝ)|)

theorem below_gap (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → comparison N t M < ENNReal.ofReal gap := by
  have ht : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hl : Tendsto (fun N : ℕ => 1 / (N : ℝ) + M * |0 - 1 / (N : ℝ)|) atTop (𝓝 0) := by
    simpa using ht.add (((tendsto_const_nhds (x := (0 : ℝ))).sub ht).abs.const_mul M)
  filter_upwards [hl.eventually (gt_mem_nhds gap_pos)] with N hN t ht
  rw [comparison, heatParticles_initial _ ht, zero_add]
  exact (ENNReal.ofReal_lt_ofReal_iff gap_pos).mpr hN

/-- The failure holds on a positive-length subinterval, for every
sufficiently large particle number and every proposed constant M. -/
theorem no_uniform_horizon (M : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      let t : ℝ := 2 * N
      let τ : ℝ := 1 / N
      let p := heatParticles N τ t
      0 < τ ∧ SmoothReference (heatProfile 0) t (1 / 2) ∧
      PointwiseReferenceEquation 0 0 0 (heatProfile 0) shearBasis 0 t ∧
      BoundedDivergence 0 0 shearBasis ∧ EntropySolution p shearBasis 0 0 0 τ t ∧
      absoluteKL (Measure.pi fun _ => torusVolume 2) (p 0) / N =
        absoluteKL (torusVolume 2) (heatProfile 1 0) ∧
      particleKL (torusVolume 2) (p 0) (heatProfile 0 0) = 0 ∧
      ¬ ∀ᵐ s ∂volume.restrict (Icc 0 t),
        particleKL (torusVolume 2) (p s) (heatProfile 0 s) ≤ comparison N t M := by
  filter_upwards [eventually_gt_atTop 0, below_gap M] with N hN hM
  intro t τ p
  have ht : 0 < t := by unfold t; positivity
  refine ⟨by unfold τ; positivity, reference _, equation _ _, zero_field _, solution hN ht,
    initial hN ht.le, heatParticles_initial N ht.le τ 0, ?_⟩
  intro h
  have hn : (N : ℝ) < t := by
    unfold t
    linarith [show 0 < (N : ℝ) by positivity]
  obtain ⟨s, hs, hst⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict h)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hn)
  have hm := hs ⟨(Nat.cast_nonneg N).trans hst.1.le, hst.2.le⟩
  exact (hM _ ht.le).not_ge ((lower hN (Ioo_subset_Icc_self hst)).trans hm)

end JabinWang.Checks.VanishingHeat
