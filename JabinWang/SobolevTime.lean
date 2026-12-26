import JabinWang.ReferenceTimeEquation
import JabinWang.DistributionalTrace
import JabinWang.PeriodicSmoothing

/-!
# Continuous representatives from spatial Lipschitz bounds

On a full-measure set of times the spatial sections have representatives with
a common Lipschitz constant. The weak time equation gives a continuous trace
for each spatial mollification at each point. Comparing two scales on good
slices yields a bound that passes to *every* time by continuity. Its limit
recovers a jointly continuous representative, including the initial law.
-/

namespace JabinWang
open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff Topology

variable {d : ℕ} {f g : ℝ → Cell d → ℝ} {T L : ℝ}

/-- After testing in space, the time derivative is an integrable scalar
source. This also covers divergence-form equations with integrable flux. -/
def SpatialTestBalance (f : ℝ → Cell d → ℝ) (T : ℝ) : Prop :=
  ∀ ψ : Cell d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∃ A, WeakTimeBalance (fun s => ∫ y, f s y * ψ y) A T

theorem ReferenceTimeEquation.testBalance (h : ReferenceTimeEquation f g T) (ht : 0 < T)
    (hg : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 T)).prod volume))
    (hf : LocallyIntegrable (Function.uncurry f) ((volume.restrict (Icc 0 T)).prod volume)) :
    SpatialTestBalance f T := by
  intro ψ hψ hc
  exact ⟨fun s => ∫ q in (0 : ℝ)..s, (∫ y, g q y * ψ y),
    (ReferenceTimeBalance.source_pairing ht.le hf hψ.continuous hc).1, _,
    (ReferenceTimeBalance.source_pairing ht.le hg hψ.continuous hc).1,
    ae_of_all _ (fun _ => rfl), h ψ hψ hc⟩

namespace SpatialTestBalance

/-- At a fixed position and scale the translated bump is an admissible
spatial test. Its time trace retains the initial pairing. -/
private theorem smooth_trace (h : SpatialTestBalance f T) (ht : 0 < T)
    (n : ℕ) (x : Cell d) :
    ∃ p : ℝ → ℝ, ContinuousOn p (Icc 0 T) ∧ p 0 = smoothSeq volume (f 0) n x ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 T), p s = smoothSeq volume (f s) n x := by
  let φ := smallBump (Cell d) n
  let ψ := fun y => φ.normed volume (x - y)
  have hd : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have hψ : ContDiff ℝ ∞ ψ := hd.comp (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport ψ :=
    (φ.hasCompactSupport_normed (μ := volume)).comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨A, hw⟩ := h ψ hψ hc
  obtain ⟨p, hp⟩ := hw.exists_trace ht.le
  have he (s) : (∫ y, f s y * ψ y) = smoothSeq volume (f s) n x := by
    rw [smoothSeq, mollify, convolution_eq_swap]
    simp only [ψ, φ, lsmul_apply, smul_eq_mul, mul_comm]
  refine ⟨p, hp.continuous, hp.initial.trans (he 0), ?_⟩
  filter_upwards [hp.agree] with s hs
  exact hs.trans (he s)

private theorem smooth_error {u v : Cell d → ℝ} (he : u =ᵐ[volume] v)
    (hL : 0 ≤ L) (hl : ∀ x y, dist (u x) (u y) ≤ L * dist x y) (n : ℕ) (x : Cell d) :
    dist (smoothSeq volume v n x) (u x) ≤ L * (smallBump (Cell d) n).rOut := by
  have hc : Continuous u := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) hl).continuous
  have heq : smoothSeq volume v n x = smoothSeq volume u n x := by
    rw [smoothSeq, smoothSeq, mollify, mollify, convolution_eq_swap, convolution_eq_swap]
    refine integral_congr_ae ?_
    filter_upwards [he] with y hy
    rw [hy]
  rw [heq]
  exact ContDiffBump.dist_normed_convolution_le hc.aestronglyMeasurable fun y hy =>
    (hl y x).trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le hL)

/-- The comparison of two smoothed sections, possibly at different points
and scales, extends from almost every time to both endpoints. -/
private theorem compare_traces {p : ℕ → Cell d → ℝ → ℝ} (ht : 0 < T) (hL : 0 ≤ L)
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ∃ u : Cell d → ℝ, u =ᵐ[volume] f s ∧ ∀ x y, dist (u x) (u y) ≤ L * dist x y)
    (hc : ∀ n x, ContinuousOn (p n x) (Icc 0 T))
    (he : ∀ n x, ∀ᵐ s ∂volume.restrict (Icc 0 T), p n x s = smoothSeq volume (f s) n x)
    (m n : ℕ) (x y : Cell d) :
    ∀ s ∈ Icc 0 T, dist (p m x s) (p n y s) ≤
      L * (smallBump (Cell d) m).rOut + L * dist x y + L * (smallBump (Cell d) n).rOut := by
  have hd : ContinuousOn (fun s => dist (p m x s) (p n y s)) (Icc 0 T) :=
    continuous_dist.comp_continuousOn ((hc m x).prodMk (hc n y))
  refine le_of_ae_le_Icc ht hd.lowerSemicontinuousOn continuousOn_const ?_
  filter_upwards [hs, he m x, he n y] with s hu hx hy
  obtain ⟨u, heq, hl⟩ := hu
  rw [hx, hy]
  refine (dist_triangle _ (u y) _).trans (add_le_add ?_ ?_)
  · exact (dist_triangle _ (u x) _).trans (add_le_add (smooth_error heq hL hl m x) (hl x y))
  · rw [dist_comm]
    exact smooth_error heq hL hl n y

/-- Uniform spatial control upgrades continuity in time at fixed positions
to continuity on the product. -/
private theorem joint {r : ℝ → Cell d → ℝ}
    (hc : ∀ x, ContinuousOn (fun s => r s x) (Icc 0 T))
    (hl : ∀ s ∈ Icc 0 T, ∀ x y, dist (r s x) (r s y) ≤ L * dist x y) :
    ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) := by
  intro z hz
  have ht : ContinuousOn (fun w : ℝ × Cell d => r w.1 z.2) (Icc 0 T ×ˢ univ) :=
    (hc z.2).comp continuousOn_fst (fun _ h => h.1)
  have hx : ContinuousWithinAt Prod.snd (Icc 0 T ×ˢ (univ : Set (Cell d))) z :=
    continuousWithinAt_snd
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun w => L * dist w.2 z.2 + dist (r w.1 z.2) (r z.1 z.2)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (dist_triangle _ (r w.1 z.2) _).trans (add_le_add_right (hl w.1 hw.1 w.2 z.2) _)
  · have h₁ := (tendsto_iff_dist_tendsto_zero.mp hx).const_mul L
    have h₂ := tendsto_iff_dist_tendsto_zero.mp (ht z hz)
    simpa only [mul_zero, add_zero] using h₁.add h₂

private theorem limit_of_comparison {p : ℕ → Cell d → ℝ → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hc : ∀ n x, ContinuousOn (p n x) (Icc 0 T))
    (hb : ∀ m n x y, ∀ s ∈ Icc 0 T, dist (p m x s) (p n y s) ≤ e m + L * dist x y + e n) :
    ∃ r : ℝ → Cell d → ℝ, ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) ∧
      (∀ s ∈ Icc 0 T, ∀ x y, dist (r s x) (r s y) ≤ L * dist x y) ∧
      ∀ s ∈ Icc 0 T, ∀ x, Tendsto (fun n => p n x s) atTop (𝓝 (r s x)) := by
  have hd (m n : ℕ) (x : Cell d) (s) (hs : s ∈ Icc 0 T) :
      dist (p m x s) (p n x s) ≤ e m + e n := by
    simpa only [dist_self, mul_zero, add_zero] using hb m n x x s hs
  have hex (s) (hs : s ∈ Icc 0 T) (x : Cell d) :
      ∃ z, Tendsto (fun n => p n x s) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn => (hd m n x s hs).trans_lt ?_⟩
    exact (add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε)
  choose! r hr using hex
  have hl (s) (hs : s ∈ Icc 0 T) (x y : Cell d) :
      dist (r s x) (r s y) ≤ L * dist x y := by
    have h := le_of_tendsto_of_tendsto ((hr s hs x).dist (hr s hs y))
      ((he.add_const (L * dist x y)).add he) (Eventually.of_forall fun n => hb n n x y s hs)
    simpa only [zero_add, add_zero] using h
  refine ⟨r, joint ?_ hl, hl, hr⟩
  intro x
  have hu : TendstoUniformlyOn (fun n => p n x) (fun s => r s x) atTop (Icc 0 T) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
    intro s hs
    apply lt_of_le_of_lt _ hn
    have h := le_of_tendsto_of_tendsto ((hr s hs x).dist (tendsto_const_nhds (x := p n x s)))
      (he.add_const (e n)) (Eventually.of_forall fun m => hd m n x s hs)
    simpa only [zero_add] using h
  exact hu.continuousOn (Eventually.of_forall fun n => hc n x)

/-- A distributional equation in time and an essential uniform spatial
Lipschitz bound select a joint continuous representative. At the initial
time the selected density agrees with the data encoded by the equation.
No temporal regularity of the spatial derivatives is required. -/
theorem continuousRepresentative (h : SpatialTestBalance f T) (ht : 0 < T)
    (h₀ : LocallyIntegrable (f 0) volume) (hL : 0 ≤ L)
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ∃ u : Cell d → ℝ, u =ᵐ[volume] f s ∧ ∀ x y, dist (u x) (u y) ≤ L * dist x y) :
    ∃ r : ℝ → Cell d → ℝ, ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) ∧
      r 0 =ᵐ[volume] f 0 ∧ (∀ᵐ s ∂volume.restrict (Icc 0 T), r s =ᵐ[volume] f s) ∧
      ∀ s ∈ Icc 0 T, ∀ x y, dist (r s x) (r s y) ≤ L * dist x y := by
  choose p hc hinit ha using h.smooth_trace ht
  have he : Tendsto (fun n => L * (smallBump (Cell d) n).rOut) atTop (𝓝 0) := by
    simpa only [mul_zero] using (smallBump_tendsto (Cell d)).const_mul L
  obtain ⟨r, hr, hl, hlim⟩ := limit_of_comparison he hc (compare_traces ht hL hs hc ha)
  refine ⟨r, hr, ?_, ?_, hl⟩
  · filter_upwards [smoothSeq_ae h₀] with x hx
    have ha₀ := hlim 0 (left_mem_Icc.mpr ht.le) x
    simp_rw [hinit] at ha₀
    exact tendsto_nhds_unique ha₀ hx
  · obtain ⟨q, hq⟩ := exists_dense_seq (Cell d)
    filter_upwards [hs, ae_restrict_mem measurableSet_Icc,
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun n => ha n (q i)))] with s hu hst hp
    obtain ⟨u, hue, hul⟩ := hu
    have hu' : Continuous u := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) hul).continuous
    have hr' : Continuous (r s) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) (hl s hst)).continuous
    have hru : r s = u := by
      refine hq.equalizer hr' hu' (funext fun i => tendsto_nhds_unique (hlim s hst (q i)) ?_)
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) he
      rw [hp i n]
      exact smooth_error hue hL hul n (q i)
    rw [hru]
    exact hue

end SpatialTestBalance

end JabinWang
