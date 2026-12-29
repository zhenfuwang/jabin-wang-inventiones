import JabinWang.JFA.WeakContinuity
import JabinWang.JFA.SpatialLipschitz

/-!
# Constructing a continuous density from its weakly continuous law

The limits of spatial mollifications agree with the given measures at
every time. The uniform comparison between scales follows first at
Sobolev times, then everywhere by continuity of the pairings.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

variable {Y : Type*} [MetricSpace Y] {L T : ℝ}

/-- Uniform spatial control upgrades continuity in time at fixed positions
to continuity on the product. -/
private theorem continuousJoint {r : ℝ → Y → ℝ}
    (hc : ∀ x, ContinuousOn (fun s => r s x) (Icc 0 T))
    (hl : ∀ s ∈ Icc 0 T, ∀ x y, dist (r s x) (r s y) ≤ L * dist x y) :
    ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) := by
  intro z hz
  have ht : ContinuousOn (fun w : ℝ × Y => r w.1 z.2) (Icc 0 T ×ˢ univ) :=
    (hc z.2).comp continuousOn_fst (fun _ h => h.1)
  have hx : ContinuousWithinAt Prod.snd (Icc 0 T ×ˢ (univ : Set (Y))) z :=
    continuousWithinAt_snd
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun w => L * dist w.2 z.2 + dist (r w.1 z.2) (r z.1 z.2)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (dist_triangle _ (r w.1 z.2) _).trans (add_le_add_right (hl w.1 hw.1 w.2 z.2) _)
  · have h₁ := (tendsto_iff_dist_tendsto_zero.mp hx).const_mul L
    have h₂ := tendsto_iff_dist_tendsto_zero.mp (ht z hz)
    simpa only [mul_zero, add_zero] using h₁.add h₂

theorem limit_of_comparison {p : ℕ → Y → ℝ → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hc : ∀ n x, ContinuousOn (p n x) (Icc 0 T))
    (hb : ∀ m n x y, ∀ s ∈ Icc 0 T, dist (p m x s) (p n y s) ≤ e m + L * dist x y + e n) :
    ∃ r : ℝ → Y → ℝ, ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) ∧
      (∀ s ∈ Icc 0 T, ∀ x y, dist (r s x) (r s y) ≤ L * dist x y) ∧
      ∀ s ∈ Icc 0 T, ∀ x, Tendsto (fun n => p n x s) atTop (𝓝 (r s x)) := by
  have hd (m n : ℕ) (x : Y) (s) (hs : s ∈ Icc 0 T) :
      dist (p m x s) (p n x s) ≤ e m + e n := by
    simpa only [dist_self, mul_zero, add_zero] using hb m n x x s hs
  have hex (s) (hs : s ∈ Icc 0 T) (x : Y) :
      ∃ z, Tendsto (fun n => p n x s) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn => (hd m n x s hs).trans_lt ?_⟩
    exact (add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε)
  choose! r hr using hex
  have hl (s) (hs : s ∈ Icc 0 T) (x y : Y) :
      dist (r s x) (r s y) ≤ L * dist x y := by
    have h := le_of_tendsto_of_tendsto ((hr s hs x).dist (hr s hs y))
      ((he.add_const (L * dist x y)).add he) (Eventually.of_forall fun n => hb n n x y s hs)
    simpa only [zero_add, add_zero] using h
  refine ⟨r, continuousJoint ?_ hl, hl, hr⟩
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

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V} {μ : Measure (Phase V)}
  [μ.IsAddHaarMeasure]
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ : ℝ}

namespace StrongVlasov
variable (h : StrongVlasov μ K e q X S σ T)
include h

theorem spatial_bound :
    ∃ L ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ {r : ℝ} (hr : 0 < r) (x y : Phase V),
        dist (smoothAt μ hr (q t) x) (smoothAt μ hr (q t) y) ≤ L * dist x y := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [h.dx,h.dv,Measure.ae_ae_of_ae_prod hb,ae_restrict_mem measurableSet_Icc]
    with t hx hg ht hT
  let U := fun z => velocityGradient q S (t,z)
  have hG (v) : WeakPartial μ (q t) (fun z => ⟪U z,v⟫) (0,v) := by
    simpa only [U,velocityGradient,real_inner_smul_left] using hg v
  exact fun _ hr x y => smoothAt_phase_lipschitz (h.path.density t hT).integrable.locallyIntegrable
    hB (ht.mono fun _ h' => h'.2.1) (ht.mono fun _ h' => h'.2.2) hx hG hr x y

/-- The single representative agrees with the given laws at both
endpoints and at every intermediate time. -/
theorem traceLimit (ht : TestContinuity μ q T) :
    ∃ r : ℝ → Phase V → ℝ, ContinuousTrace r T ∧
      (∃ L ≥ 0, ∀ s ∈ Icc 0 T, ∀ x y, dist (r s x) (r s y) ≤ L * dist x y) ∧
      ∀ s ∈ Icc 0 T, r s =ᵐ[μ] q s := by
  obtain ⟨L,hL,hb⟩ := h.spatial_bound
  let p n (z : Phase V) (s : ℝ) := smoothAt μ (level_pos n) (q s) z
  let err n := L * (2 * level n)
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (level_limit.const_mul 2).const_mul L
  have hc n z : ContinuousOn (p n z) (Icc 0 T) := ht.smoothAt h.path (level_pos n) z
  have hh (m n : ℕ) (x y : Phase V) : ∀ s ∈ Icc 0 T,
      dist (p m x s) (p n y s) ≤ err m + L * dist x y + err n := by
    have hd := continuous_dist.comp_continuousOn ((hc m x).prodMk (hc n y))
    refine le_of_ae_le_Icc h.positive hd.lowerSemicontinuousOn continuousOn_const ?_
    filter_upwards [hb,ae_restrict_mem measurableSet_Icc] with s hs hst
    exact (compare_scales (h.path.density s hst).integrable.locallyIntegrable hL hs
      (level_pos m) (level_pos n) x y).trans_eq (by unfold err; ring)
  obtain ⟨r,hr,hLip,hl⟩ := limit_of_comparison he hc hh
  refine ⟨r,hr,⟨L,hL,hLip⟩,?_⟩
  intro s hs
  filter_upwards [smoothAt_lebesgue level_pos level_limit
    (h.path.density s hs).integrable.locallyIntegrable] with z hz
  exact tendsto_nhds_unique (hl s hs z) (hz (fun _ => z)
    (fun j => by rw [dist_self]; exact mul_nonneg (by norm_num) (level_pos j).le))

end StrongVlasov
end
end JabinWang.JFA
