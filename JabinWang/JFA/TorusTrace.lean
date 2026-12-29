import JabinWang.JFA.TorusSobolev
import JabinWang.JFA.Representative

/-!
# Continuous representatives of periodic lifts

Local integrability replaces the finite total mass used for the
Euclidean representative. The mollified values and their uniform
limit respect every lattice period, including at the two traces.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

theorem periodic_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    (m : Measure Y) [m.IsAddHaarMeasure] {f : Y → ℝ} {a : Y} {r : ℝ}
    (hr : 0 < r) (hf : Function.Periodic f a) : Function.Periodic (smoothAt m hr f) a := by
  intro z
  change (∫ y, (bump Y hr).normed m y • f (z+a-y) ∂m) =
    ∫ y, (bump Y hr).normed m y • f (z-y) ∂m
  simp_rw [add_sub_right_comm z a,hf _]

namespace Sobolev
variable (h : C.Sobolev dx dv q X S T)
include h

theorem smoothAt_continuity (ht : TestContinuity (dx.prod dv) q T)
    {r : ℝ} (hr : 0 < r) (x : Phase V) :
    ContinuousOn (fun t => smoothAt (dx.prod dv) hr (q t) x) (Icc 0 T) := by
  let χ := bump (Phase V) hr
  let ψ := fun y => χ.normed (dx.prod dv) (x-y)
  have hd : ContDiff ℝ ∞ (χ.normed (dx.prod dv)) := χ.contDiff_normed
  have hψ : ContDiff ℝ ∞ ψ := hd.comp (contDiff_const.sub contDiff_id)
  have hs : HasCompactSupport ψ :=
    (χ.hasCompactSupport_normed (μ := dx.prod dv)).comp_homeomorph (Homeomorph.subLeft x)
  refine (ht ψ hψ hs).congr fun t hst => ?_
  have hp := h.path.density t hst
  rw [smoothAt_eq,laws,density_integral hp.measurable (ae_of_all _ hp.nonneg)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem spatial_bound :
    ∃ L ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ {r : ℝ} (hr : 0 < r) (x y : Phase V),
        dist (smoothAt (dx.prod dv) hr (q t) x) (smoothAt (dx.prod dv) hr (q t) y) ≤ L * dist x y := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [h.dxWeak,h.dvWeak,Measure.ae_ae_of_ae_prod hb,ae_restrict_mem measurableSet_Icc]
    with t hx hg ht hT
  let U := fun z => velocityGradient q S (t,z)
  have hG (v) : WeakPartial (dx.prod dv) (q t) (fun z => ⟪U z,v⟫) (0,v) := by
    simpa only [U,velocityGradient,real_inner_smul_left] using hg v
  exact fun _ hr x y => smoothAt_phase_lipschitz (h.integrable t hT)
    hB (ht.mono fun _ h' => h'.2.1) (ht.mono fun _ h' => h'.2.2) hx hG hr x y

/-- The single representative agrees with the given laws at both
endpoints and at every intermediate time. -/
theorem traceLimit (ht : TestContinuity (dx.prod dv) q T) :
    ∃ r : ℝ → Phase V → ℝ, ContinuousTrace r T ∧
      (∀ t ∈ Icc 0 T, ∀ a ∈ C.lattice, Function.Periodic (r t) (a,0)) ∧
      (∃ L ≥ 0, ∀ s ∈ Icc 0 T, ∀ x y, dist (r s x) (r s y) ≤ L * dist x y) ∧
      ∀ s ∈ Icc 0 T, r s =ᵐ[(dx.prod dv)] q s := by
  obtain ⟨L,hL,hb⟩ := h.spatial_bound
  let p n (z : Phase V) (s : ℝ) := smoothAt (dx.prod dv) (level_pos n) (q s) z
  let err n := L * (2 * level n)
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (level_limit.const_mul 2).const_mul L
  have hc n z : ContinuousOn (p n z) (Icc 0 T) := h.smoothAt_continuity ht (level_pos n) z
  have hh (m n : ℕ) (x y : Phase V) : ∀ s ∈ Icc 0 T,
      dist (p m x s) (p n y s) ≤ err m + L * dist x y + err n := by
    have hd := continuous_dist.comp_continuousOn ((hc m x).prodMk (hc n y))
    refine le_of_ae_le_Icc h.positive hd.lowerSemicontinuousOn continuousOn_const ?_
    filter_upwards [hb,ae_restrict_mem measurableSet_Icc] with s hs hst
    exact (compare_scales (h.integrable s hst) hL hs
      (level_pos m) (level_pos n) x y).trans_eq (by unfold err; ring)
  obtain ⟨r,hr,hLip,hl⟩ := limit_of_comparison he hc hh
  refine ⟨r,hr,?_,⟨L,hL,hLip⟩,?_⟩
  · intro t ht a ha z
    have h1 := hl t ht (z + (a,0))
    refine tendsto_nhds_unique h1 ((hl t ht z).congr' (Eventually.of_forall fun n => ?_))
    exact (periodic_smooth (dx.prod dv) (level_pos n) (h.periodic.slice t a ha) z).symm
  intro s hs
  filter_upwards [smoothAt_lebesgue level_pos level_limit
    (h.integrable s hs)] with z hz
  exact tendsto_nhds_unique (hl s hs z) (hz (fun _ => z)
    (fun j => by rw [dist_self]; exact mul_nonneg (by norm_num) (level_pos j).le))

theorem continuous_version (ht : TestContinuity (dx.prod dv) q T) :
    ∃ r : ℝ → Phase V → ℝ, Continuous (Function.uncurry r) ∧ C.Periodic (Function.uncurry r) ∧
      (∀ t z, 0 ≤ r t z) ∧ ∀ t ∈ Icc 0 T, r t =ᵐ[dx.prod dv] q t := by
  obtain ⟨v,hv,hper,_,he⟩ := h.traceLimit ht
  let clamp (t : ℝ) := max 0 (min t T)
  have hc : Continuous clamp := continuous_const.sup (continuous_id.inf continuous_const)
  have hb : ∀ t, clamp t ∈ Icc 0 T := fun _ =>
    ⟨le_max_left _ _,max_le h.positive.le (min_le_right _ _)⟩
  let r (s : ℝ) (z : Phase V) := max (v (clamp s) z) 0
  have hr : Continuous (Function.uncurry r) :=
    (ContinuousOn.comp_continuous hv ((hc.comp continuous_fst).prodMk continuous_snd)
      (fun w => ⟨hb w.1,mem_univ _⟩)).sup continuous_const
  refine ⟨r,hr,?_,fun _ _ => le_max_right _ _,?_⟩
  · intro a ha w
    change max (v (clamp (w.1+0)) (w.2+(a,0))) 0 = max (v (clamp w.1) w.2) 0
    rw [add_zero,hper _ (hb _) a ha _]
  · intro t hs
    filter_upwards [he t hs] with z hz
    simp only [r,clamp,min_eq_left hs.2,max_eq_right hs.1,hz,
      max_eq_left ((h.path.density _ hs).nonneg z)]

end Sobolev

end
end JabinWang.JFA.TorusCell
