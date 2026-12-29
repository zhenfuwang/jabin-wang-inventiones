import JabinWang.JFA.FoldCutoff
import JabinWang.JFA.Spacetime

/-!
# Compact distributional tests and bounded smooth tests

Both transport and weak differentiation in one velocity direction are
instances of the same weak identity. The radial cutoff only requires the
drift divided by one plus the space-time norm to be integrable.
-/

namespace JabinWang.JFA
open MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [SigmaFinite m]
  {p : ℝ → Y → ℝ} {T t r : ℝ} {A : ℝ × Y → ℝ × Y} {c φ : ℝ × Y → ℝ}

/-- A directional derivative with a zeroth order term. -/
def weakOp (A : ℝ × Y → ℝ × Y) (c φ : ℝ × Y → ℝ) (w : ℝ × Y) :=
  fderiv ℝ φ w (A w) + c w * φ w

def pairing (m : Measure Y) (p : ℝ → Y → ℝ) (φ : ℝ × Y → ℝ) (t : ℝ) :=
  ∫ y, φ (t,y) ∂laws m p t

/-- A distributional identity for compact smooth tests. Use r = 1 and
c = 0 for the continuity equation, r = 0 for integration by parts. -/
structure WeakRule (m : Measure Y) (p : ℝ → Y → ℝ) (T : ℝ)
    (A : ℝ × Y → ℝ × Y) (c : ℝ × Y → ℝ) (r : ℝ) (B : Boundary Y := .free Y) : Prop where
  growth : Integrable (fun w => ‖A w‖ / (1 + ‖w‖)) (flow m p T)
  selected : ∀ ψ : ℝ × Y → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → B.Glued ψ →
    ∀ t ∈ Icc 0 T, Integrable (weakOp A c ψ) (flow m p t) ∧
      r * (pairing m p ψ t - pairing m p ψ 0) = ∫ w, weakOp A c ψ w ∂flow m p t

omit [BorelSpace Y] [FiniteDimensional ℝ Y] [SigmaFinite m] in
theorem WeakRule.tests (h : WeakRule m p T A c r) (ψ : ℝ × Y → ℝ)
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∀ t ∈ Icc 0 T, Integrable (weakOp A c ψ) (flow m p t) ∧
      r * (pairing m p ψ t - pairing m p ψ 0) = ∫ w, weakOp A c ψ w ∂flow m p t :=
  h.selected ψ hd hs (Boundary.free_glued ψ)

omit [BorelSpace Y] [MeasurableSpace Y] in
theorem weakOp_radial (A : ℝ × Y → ℝ × Y) (c : ℝ × Y → ℝ)
    (h : ContDiff ℝ ∞ φ) (n : ℕ) (w : ℝ × Y) :
    weakOp A c (radial n * φ) w =
      radial n w * weakOp A c φ w + fderiv ℝ (radial n) w (A w) * φ w := by
  have he := (((radial_smooth n).differentiable (by simp) w).hasFDerivAt.mul
    (h.differentiable (by simp) w).hasFDerivAt).fderiv
  unfold weakOp
  rw [he]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    Pi.mul_apply,smul_eq_mul]
  ring

omit [SigmaFinite m] in
theorem pairing_radial {C : ℝ} (hp : Density m (p t)) (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ y, ‖φ (t,y)‖ ≤ C) :
    Tendsto (fun n => pairing m p (radial n * φ) t) atTop (𝓝 (pairing m p φ t)) := by
  haveI : IsProbabilityMeasure (laws m p t) := hp.probability
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (((radial_smooth n).continuous.mul hφ.continuous).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (radial_mem n (t,y)).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (radial_mem n (t,y)).2).trans (hb y)
  · simpa using (radial_limit (t,y)).mul_const (φ (t,y))

/-- Bounded smooth functions are admissible if the full material
derivative is integrable. No bound on spatial derivatives is needed. -/
theorem WeakRule.bounded (h : WeakRule m p T A c r)
    (hp : DensityPath m p T) (ht : t ∈ Icc 0 T) (hφ : ContDiff ℝ ∞ φ)
    {C : ℝ} (hb : ∀ s ∈ Icc 0 T, ∀ y, ‖φ (s,y)‖ ≤ C)
    (hi : Integrable (weakOp A c φ) (flow m p t)) :
    r * (pairing m p φ t - pairing m p φ 0) = ∫ w, weakOp A c φ w ∂flow m p t := by
  obtain ⟨B,hB,hv⟩ := radial_bound (ℝ × Y)
  have hg := h.growth.mono_measure (flow_mono m p ht.2)
  have hh n := h.tests _ ((radial_smooth n).mul hφ) (radial_compact n).mul_right t ht
  have hl : Tendsto (fun n => ∫ w, weakOp A c (radial n * φ) w ∂flow m p t) atTop
      (𝓝 (∫ w, weakOp A c φ w ∂flow m p t)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun w => ‖weakOp A c φ w‖ + (B * (‖A w‖ / (1 + ‖w‖))) * C)
      (fun n => (hh n).1.aestronglyMeasurable) (hi.norm.add ((hg.const_mul B).mul_const C))
      ?_ (ae_of_all _ fun w => ?_)
    · intro n
      filter_upwards [flow_time m p t] with w hw
      rw [weakOp_radial A c hφ]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_of_nonneg (radial_mem n w).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (radial_mem n w).2
      · rw [norm_mul]
        exact mul_le_mul (hv n w (A w)) (hb w.1 ⟨hw.1,hw.2.trans ht.2⟩ w.2)
          (norm_nonneg _) (by positivity)
    · simp_rw [weakOp_radial A c hφ]
      simpa using ((radial_limit w).mul_const (weakOp A c φ w)).add
        ((radial_deriv_limit w (A w)).mul_const (φ w))
  have h0 := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hleft := ((pairing_radial (hp.density t ht) hφ (hb t ht)).sub
    (pairing_radial (hp.density 0 h0) hφ (hb 0 h0))).const_mul r
  exact tendsto_nhds_unique (hleft.congr' (Eventually.of_forall fun n => (hh n).2)) hl

end
end JabinWang.JFA
