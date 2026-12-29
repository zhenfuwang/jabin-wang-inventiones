import JabinWang.JFA.KineticBump

/-!
# Mollifiers with moving centers

At a Lebesgue point one can move the center by a bounded multiple of
the radius. This allows both endpoints of the time interval to be
treated using tests supported strictly inside the interval.
-/

namespace JabinWang.JFA
open MeasureTheory Measure Metric Filter Set ContinuousLinearMap Function
open scoped Convolution ContDiff Topology
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {r : ℕ → ℝ} {f : E → F}

/-- Vector-valued convolution with a normalized bump. -/
def smoothAt (μ : Measure E) {r : ℝ} (hr : 0 < r) (f : E → F) : E → F :=
  ((bump E hr).normed μ ⋆[lsmul ℝ ℝ, μ] f)

theorem smoothAt_eq {r : ℝ} (hr : 0 < r) (f : E → F) (x : E) :
    smoothAt μ hr f x = ∫ y, (bump E hr).normed μ (x-y) • f y ∂μ := by
  rw [smoothAt,convolution_eq_swap]
  rfl

theorem smoothAt_smooth {r : ℝ} (hr : 0 < r) (hf : LocallyIntegrable f μ) :
    ContDiff ℝ ∞ (smoothAt μ hr f) :=
  (bump E hr).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (bump E hr).contDiff_normed hf

theorem smoothAt_integrable {r : ℝ} (hr : 0 < r) (hf : LocallyIntegrable f μ) (x : E) :
    Integrable (fun y => (bump E hr).normed μ (x-y) • f y) μ := by
  have hh := (bump E hr).hasCompactSupport_normed (μ := μ)
  exact (hh.convolutionExists_left (lsmul ℝ ℝ)
    (bump E hr).continuous_normed hf x).integrable_swap

theorem bump_mass (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) (x : E) :
    (∫ y, (bump E hr).normed μ (x-y) ∂μ) = 1 := by
  rw [integral_sub_left_eq_self,(bump E hr).integral_normed]

theorem bump_support {r : ℝ} (hr : 0 < r) {x y : E}
    (h : (bump E hr).normed μ (x-y) ≠ 0) : dist y x < 2*r := by
  have hy : x-y ∈ support ((bump E hr).normed μ) := h
  rw [(bump E hr).support_normed_eq,mem_ball,dist_zero_right] at hy
  rw [dist_eq_norm_sub']
  exact hy

theorem smoothAt_bound_ae {r : ℝ} (hr : 0 < r) (x : E) {B : ℝ}
    (hb : ∀ᵐ y ∂μ, y ∈ ball x (2*r) → ‖f y‖ ≤ B) :
    ‖smoothAt μ hr f x‖ ≤ B := by
  rw [smoothAt_eq]
  have hi := integrable_of_integral_eq_one (bump_mass μ hr x)
  refine norm_integral_le_of_norm_le (hi.mul_const B) (hb.mono fun y hy => ?_) |>.trans ?_
  · rw [norm_smul, Real.norm_of_nonneg ((bump E hr).nonneg_normed _)]
    by_cases hz : (bump E hr).normed μ (x-y) = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (hy (bump_support hr hz)) ((bump E hr).nonneg_normed _)
  · rw [integral_mul_const,bump_mass,one_mul]

theorem smoothAt_bound {r : ℝ} (hr : 0 < r) (x : E) {B : ℝ}
    (hb : ∀ y ∈ ball x (2*r), ‖f y‖ ≤ B) :
    ‖smoothAt μ hr f x‖ ≤ B :=
  smoothAt_bound_ae hr x (ae_of_all _ hb)

variable [CompleteSpace F]

theorem smoothAt_distance {r : ℝ} (hr : 0 < r) (x : E) {c : F} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : AEStronglyMeasurable f μ) (hb : ∀ y ∈ ball x (2*r), dist (f y) c ≤ ε) :
    dist (smoothAt μ hr f x) c ≤ ε :=
  dist_convolution_le hε (bump E hr).support_normed_eq.subset
    (bump E hr).nonneg_normed (bump E hr).integral_normed hf hb

/-- This statement gives a single full-measure set for every admissible
sequence of centers. -/
theorem smoothAt_lebesgue (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, ∀ k : ℕ → E, (∀ j, dist (k j) x ≤ 3 * r j) →
      Tendsto (fun j => smoothAt μ (hr j) f (k j)) atTop (𝓝 (f x)) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hf] with x hx
  intro k hk
  have h5 : Tendsto (fun j => 5 * r j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr0.const_mul 5,
      Eventually.of_forall fun j => mul_pos (by norm_num) (hr j)⟩
  have hu := (hx.comp (Besicovitch.tendsto_filterAt μ x)).comp h5
  simp only at hu
  simp_rw [smoothAt_eq]
  apply tendsto_integral_smul_of_tendsto_average_norm_sub
    (5 ^ Module.finrank ℝ E) hu
  · exact Eventually.of_forall fun _ => hf.integrableOn_isCompact (isCompact_closedBall _ _)
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => (bump_mass μ (hr j) _).symm)
  · refine Eventually.of_forall fun j y hy => ?_
    have h := bump_support (μ := μ) (hr j) (x := k j) (y := y) hy
    exact (dist_triangle y (k j) x).trans (by linarith [hk j])
  · exact Eventually.of_forall fun j y => bump_bound μ (hr j) x _ (by norm_num)

/-- Pointwise convergence at a trace using only continuity relative to
a closed time cylinder. -/
theorem smoothAt_trace (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hf : AEStronglyMeasurable f μ) {s : Set E} {x : E}
    (hc : ContinuousWithinAt f s x) (k : ℕ → E) (hk : ∀ j, dist (k j) x ≤ 3 * r j)
    (hs : ∀ j, ball (k j) (2*r j) ⊆ s) :
    Tendsto (fun j => smoothAt μ (hr j) f (k j)) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (half_pos hε)
  have hl : Tendsto (fun j => 5 * r j) atTop (𝓝 0) := by simpa using hr0.const_mul 5
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with j hj
  refine (smoothAt_distance (hr j) (k j) (half_pos hε).le hf ?_).trans_lt (half_lt_self hε)
  intro y hy
  exact (hc' (hs j hy) ((dist_triangle y (k j) x).trans_lt
    (by linarith [mem_ball.mp hy,hk j]))).le

end
end JabinWang.JFA
