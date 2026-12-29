import JabinWang.JFA.ShiftedMollifier

/-!
# Control of the derivative produced by moving the time center

The time reparametrization creates a small multiple of the time
derivative of a mollification. The derivative itself need not converge.
The product is controlled by the local oscillation of the function.
-/

namespace JabinWang.JFA
open MeasureTheory Metric Filter Set
open scoped ContDiff Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {f : E → ℝ}

theorem smoothAt_const_sub {r : ℝ} (hr : 0 < r) (hf : LocallyIntegrable f μ) (c : ℝ) :
    smoothAt μ hr (fun x => f x - c) = fun x => smoothAt μ hr f x - c := by
  funext x
  have hi := smoothAt_integrable hr hf x
  have hc := (integrable_of_integral_eq_one (bump_mass μ hr x)).smul_const c
  rw [smoothAt_eq,smoothAt_eq]
  simp_rw [smul_sub]
  rw [integral_sub hi hc,integral_smul_const,bump_mass,one_smul]

theorem correction_bound (μ : Measure E) [μ.IsAddHaarMeasure] (v : E) :
    ∃ C ≥ 0, ∀ {r : ℝ} (hr : 0 < r) (f : E → ℝ), LocallyIntegrable f μ →
      ∀ x : E, ∀ c ε : ℝ, 0 ≤ ε → (∀ y ∈ closedBall x (2*r), ‖f y - c‖ ≤ ε) →
        ‖r * fderiv ℝ (smoothAt μ hr f) x v‖ ≤ C * ε := by
  obtain ⟨K,hK,hb⟩ := bump_deriv_majorant μ
  refine ⟨K * ‖v‖,by positivity,?_⟩
  intro r hr f hf x c ε hε ho
  have he : fderiv ℝ (smoothAt μ hr f) x =
      fderiv ℝ (smoothAt μ hr (fun y => f y - c)) x := by
    rw [smoothAt_const_sub hr hf, fderiv_sub_const]
  have hi : LocallyIntegrable (fun y => f y - c) μ := hf.sub (locallyIntegrable_const _)
  have hr' : 0 < 2*r := by positivity
  have hv := (integrable_of_integral_eq_one (bump_mass μ hr' x)).const_mul (K * ‖v‖ * ε)
  rw [he,show smoothAt μ hr (fun y => f y - c) =
    mollify μ (bump E hr) (fun y => f y - c) from rfl,
    fderiv_mollify _ hi,← integral_const_mul]
  refine (norm_integral_le_of_norm_le hv (ae_of_all _ fun y => ?_)).trans_eq ?_
  · by_cases hy : y ∈ closedBall x (2*r)
    · rw [mul_left_comm, norm_mul]
      exact (mul_le_mul (ho y hy) (hb hr (x-y) v) (norm_nonneg _) hε).trans_eq (by ring)
    · have hh : x-y ∉ tsupport ((bump E hr).normed μ) := by
        rw [(bump E hr).tsupport_normed_eq,mem_closedBall,dist_zero_right]
        exact fun hx => hy (by rw [mem_closedBall,dist_eq_norm_sub']; exact hx)
      rw [fderiv_of_notMem_tsupport ℝ hh,ContinuousLinearMap.zero_apply,mul_zero,mul_zero,norm_zero]
      exact mul_nonneg (by positivity) ((bump E hr').nonneg_normed _)
  · rw [integral_const_mul,bump_mass,mul_one]

/-- The scaled derivative tends to zero at continuity points, including
one-sided traces when the sampling balls stay inside the cylinder. -/
theorem correction_limit {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hf : LocallyIntegrable f μ) {s : Set E} {x : E}
    (hc : ContinuousWithinAt f s x) (k : ℕ → E) (hk : ∀ j, dist (k j) x ≤ 3 * r j)
    (hs : ∀ j, closedBall (k j) (2*r j) ⊆ s) (v : E) :
    Tendsto (fun j => r j * fderiv ℝ (smoothAt μ (hr j) f) (k j) v) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := correction_bound μ v
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε / (C+1) := by positivity
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousWithinAt_iff.mp hc _ hp
  have hl : Tendsto (fun j => 5 * r j) atTop (𝓝 0) := by simpa using hr0.const_mul 5
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with j hj
  rw [dist_zero_right]
  refine (hb (hr j) f hf _ (f x) _ hp.le ?_).trans_lt ?_
  · intro y hy
    rw [← dist_eq_norm_sub]
    exact (hc' (hs j hy) ((dist_triangle y (k j) x).trans_lt
      (by linarith [mem_closedBall.mp hy,hk j]))).le
  · rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith

end
end JabinWang.JFA
