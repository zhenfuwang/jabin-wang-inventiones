import JabinWang.JFA.StrongVlasov

/-!
# Uniform spatial estimates for the strong reference

The phase norm is the maximum of the position and velocity norms.
The constant in the Lipschitz bound is independent of the dimension.
-/

namespace JabinWang.JFA
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
  {m : Measure E} [m.IsAddHaarMeasure] {g : E → ℝ} {r s B : ℝ}

private theorem twice (hf : LocallyIntegrable g m)
    (φ ψ : ContDiffBump (0 : E)) (x : E) :
    ((φ.normed m ⋆[lsmul ℝ ℝ, m] ψ.normed m) ⋆[lsmul ℝ ℝ, m] g) x =
      mollify m φ (mollify m ψ g) x := by
  have hφ : Continuous (φ.normed m) := φ.continuous_normed
  have hψ : Continuous (ψ.normed m) := ψ.continuous_normed
  have hφc : HasCompactSupport (φ.normed m) := φ.hasCompactSupport_normed
  have hψc : HasCompactSupport (ψ.normed m) := ψ.hasCompactSupport_normed
  refine convolution_assoc (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ)
    (by simp [mul_assoc]) hφ.aestronglyMeasurable hψ.aestronglyMeasurable
    hf.aestronglyMeasurable ?_ ?_ ?_
  · exact ae_of_all _ (hφc.convolutionExists_left _ hφ hψ.locallyIntegrable)
  · exact ae_of_all _ (hψc.norm.convolutionExists_left _ hψ.norm (fun y => (hf y).norm))
  · exact hφc.norm.convolutionExists_left _ hφ.norm
      (hψc.norm.continuous_convolution_left _ hψ.norm (fun y => (hf y).norm)).locallyIntegrable x

theorem smoothAt_comm (hf : LocallyIntegrable g m) (hr : 0 < r) (hs : 0 < s) (x : E) :
    smoothAt m hr (smoothAt m hs g) x = smoothAt m hs (smoothAt m hr g) x := by
  let φ := bump E hr
  let ψ := bump E hs
  have he : φ.normed m ⋆[lsmul ℝ ℝ, m] ψ.normed m =
      ψ.normed m ⋆[lsmul ℝ ℝ, m] φ.normed m := by
    funext y
    rw [convolution_eq_swap, convolution_def]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  change mollify m φ (mollify m ψ g) x = mollify m ψ (mollify m φ g) x
  rw [← twice hf,← twice hf,he]

theorem compare_scales (hf : LocallyIntegrable g m) (hB : 0 ≤ B)
    (hl : ∀ {r : ℝ} (hr : 0 < r) (x y : E),
      dist (smoothAt m hr g x) (smoothAt m hr g y) ≤ B * dist x y)
    (hr : 0 < r) (hs : 0 < s) (x y : E) :
    dist (smoothAt m hr g x) (smoothAt m hs g y) ≤
      B * (2*s) + B * dist x y + B * (2*r) := by
  have hb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      dist (smoothAt m ha (smoothAt m hb g) x) (smoothAt m hb g x) ≤ B * (2*a) :=
    smoothAt_distance ha x (by positivity)
      (smoothAt_smooth hb hf).continuous.aestronglyMeasurable fun w hw =>
        (hl hb w x).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hw).le hB)
  have h := hb hr hs
  rw [smoothAt_comm hf] at h
  refine (dist_triangle _ (smoothAt m hs g x) _).trans ?_
  exact (add_le_add ((dist_triangle_left _ _ _).trans (add_le_add (hb hs hr) h))
    (hl hs x y)).trans_eq (by ring)

variable {μ : Measure (Phase V)} [μ.IsAddHaarMeasure]
  {f : Phase V → ℝ} {X G : Phase V → V}

theorem smoothAt_phase_lipschitz (hf : LocallyIntegrable f μ)
    (hB : 0 ≤ B) (hx : ∀ᵐ z ∂μ, ‖X z‖ ≤ B) (hg : ∀ᵐ z ∂μ, ‖G z‖ ≤ B)
    (hX : ∀ v, WeakPartial μ f (fun z => ⟪X z,v⟫) (v,0))
    (hG : ∀ v, WeakPartial μ f (fun z => ⟪G z,v⟫) (0,v))
    (hr : 0 < r) (x y : Phase V) :
    dist (smoothAt μ hr f x) (smoothAt μ hr f y) ≤ 2 * B * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_univ : Convex ℝ (univ : Set (Phase V))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (smoothAt_smooth hr hf).differentiable (by simp) z)
    (fun z _ => ?_) (mem_univ y) (mem_univ x)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hd (Y : Phase V → V) (a : V) (u : Phase V) (ha : ‖a‖ ≤ ‖v‖)
      (hb : ∀ᵐ w ∂μ, ‖Y w‖ ≤ B) (hw : WeakPartial μ f (fun w => ⟪Y w,a⟫) u) :
      ‖fderiv ℝ (smoothAt μ hr f) z u‖ ≤ B * ‖v‖ := by
    have he : fderiv ℝ (smoothAt μ hr f) z u = smoothAt μ hr (fun w => ⟪Y w,a⟫) z :=
      hw.mollify (bump _ hr) hf _
    rw [he]
    exact smoothAt_bound_ae _ _ (hb.mono fun w h _ =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul h ha (norm_nonneg _) hB))
  have hv : (v.1,(0:V)) + (0,v.2) = v := by simp
  conv_lhs => rw [← hv, map_add]
  simp only [Prod.norm_def] at hd ⊢
  exact (norm_add_le _ _).trans ((add_le_add
    (hd X _ _ (le_max_left _ _) hx (hX v.1))
    (hd G _ _ (le_max_right _ _) hg (hG v.2))).trans_eq (by ring))

end
end JabinWang.JFA
