import JabinWang.JFA.VlasovTightness

/-!
# From local uniform convergence to convergence in total variation
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open Metric
open scoped Topology
variable {I Y : Type*} {l : Filter I} {p q : Y → ℝ} {u : I → Y → ℝ} {B L : ℝ}

theorem uniform_lip [PseudoMetricSpace Y] (hL : 0 ≤ L)
    (hu : ∀ i x y, dist (u i x) (u i y) ≤ L * dist x y)
    (hp : ∀ x y, dist (p x) (p y) ≤ L * dist x y)
    (h : ∀ x, Tendsto (fun i => u i x) l (𝓝 (p x))) {K : Set Y} (hk : IsCompact K) :
    TendstoUniformlyOn u p l K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let r := ε / (3*(L+1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨A,_,ha,hk'⟩ := hk.finite_cover_balls hr
  have hl : ∀ᶠ i in l, ∀ x ∈ A, dist (p x) (u i x) < ε/3 :=
    ha.eventually_all.mpr fun x _ => (Metric.tendsto_nhds.mp (h x) (ε/3) (by positivity)).mono
      fun i hi => by rwa [dist_comm]
  filter_upwards [hl] with i hi
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hk' hx)
  have hu' := hu i y x
  rw [dist_comm y] at hu'
  have hr' := (lt_div_iff₀ (by positivity : 0 < 3*(L+1))).mp (mem_ball.mp he)
  linarith [hp x y,hi y hy,dist_triangle (p x) (p y) (u i x),
    dist_triangle (p y) (u i y) (u i x),dist_nonneg (x := x) (y := y)]

section
variable [MeasurableSpace Y] {m : Measure Y}

def variation (m : Measure Y) (p q : Y → ℝ) := ∫ y, |p y-q y| ∂m

theorem variation_nonneg (m : Measure Y) (p q : Y → ℝ) : 0 ≤ variation m p q :=
  integral_nonneg fun _ => abs_nonneg _

theorem variation_symm (m : Measure Y) (p q : Y → ℝ) :
    variation m p q = variation m q p :=
  integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)

theorem variation_triangle {r : Y → ℝ} (hp : Integrable p m) (hq : Integrable q m)
    (hr : Integrable r m) :
    variation m p r ≤ variation m p q + variation m q r := by
  unfold variation
  erw [← integral_add (hp.sub hq).abs (hq.sub hr).abs]
  exact integral_mono (hp.sub hr).abs ((hp.sub hq).abs.add (hq.sub hr).abs)
    fun y => abs_sub_le _ _ _

theorem observe_dist (hp : Integrable p m) (hq : Integrable q m)
    {g : Y → ℝ} (hg : MemLp g ⊤ m) (hb : ∀ᵐ y ∂m, |g y| ≤ B) :
    dist (observe m p g) (observe m q g) ≤ variation m p q * B := by
  have h1 : Integrable (fun y => p y * g y) m := hp.mul_of_top_left hg
  have h2 : Integrable (fun y => q y * g y) m := hq.mul_of_top_left hg
  rw [observe,observe,variation,dist_eq_norm,← integral_sub h1 h2,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hp.sub hq).abs.mul_const B) ?_
  filter_upwards [hb] with y hy
  rw [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

end

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [IsLocallyFiniteMeasure m]
    [l.NeBot]

theorem local_mass_bound (hu : ∀ i, Integrable (u i) m) (hn : ∀ i y, 0 ≤ u i y)
    (hb : ∀ i, (∫ y, u i y ∂m) ≤ B)
    (hp : Continuous p) (hpos : ∀ y, 0 ≤ p y)
    (hl : ∀ K : Set Y, IsCompact K → TendstoUniformlyOn u p l K) :
    Integrable p m ∧ (∫ y, p y ∂m) ≤ B := by
  let K := fun n : ℕ => closedBall (0:Y) n
  have hk (n) : IsCompact (K n) := isCompact_closedBall _ _
  have hi (n) : IntegrableOn p (K n) m := hp.continuousOn.integrableOn_compact (hk n)
  refine fatou_bound (F := fun n => (K n).indicator p)
    (fun n => (hi n).integrable_indicator (hk n).measurableSet)
    (fun n => ae_of_all _ (fun y => Set.indicator_nonneg (fun x _ => hpos x) y))
    hp.measurable ?_ ?_
  · refine ae_of_all _ fun y => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖y‖)] with n hn
    exact (indicator_of_mem (show y ∈ K n by simpa [K,mem_closedBall] using hn) p).symm
  intro n
  rw [integral_indicator (hk n).measurableSet]
  haveI : IsFiniteMeasure (m.restrict (K n)) := ⟨by simpa using (hk n).measure_lt_top (μ := m)⟩
  exact le_of_tendsto' (uniform_integral (ae_restrict_mem (hk n).measurableSet)
    (fun i => (hu i).restrict) (hi n) (hl _ (hk n)))
    fun i => (setIntegral_le_integral (hu i) (ae_of_all _ (hn i))).trans (hb i)


end
end JabinWang.JFA.Split
