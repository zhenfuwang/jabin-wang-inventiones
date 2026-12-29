import JabinWang.JFA.TraceEstimates
import JabinWang.JointMeasurable

/-!
# Choosing a jointly measurable path of weak limits

A reference probability gives a measurable representative at every
time in a compact interval. On the half-line we use the representative
on the interval ending at the next integer.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal
variable {J Y : Type*} [MeasurableSpace Y] {m : Measure Y} {G : Weighting m}
    {T : ℝ} {p : Y → ℝ} {q : ℝ → Y → ℝ}

theorem indicator_top {A : Set Y} (hA : MeasurableSet A) :
    MemLp (A.indicator (fun _ => (1:ℝ))) ∞ m := by
  refine top_of_abs (measurable_const.indicator hA) (C := 1) fun y => ?_
  by_cases hy : y ∈ A <;> simp [hy]

theorem weakContinuous.setwise (h : weakContinuous m q T) (G : Weighting m)
    {A : Set Y} (hA : MeasurableSet A) :
    ContinuousOn (fun t => ∫ y in A, G.scale (q t) y ∂G.base) (Icc 0 T) := by
  refine (h _ (indicator_top hA)).congr fun t _ => ?_
  rw [observe,← G.paired,← integral_indicator hA]
  exact integral_congr_ae (ae_of_all _ fun y => by by_cases hy : y ∈ A <;> simp [hy])

theorem joint_interval [MeasurableSpace.CountablyGenerated Y] (hg : Density m G.g)
    (hq : ∀ t ∈ Icc 0 T, Density m (q t)) (hc : weakContinuous m q T) :
    ∃ u : ℝ → Y → ℝ, Measurable (Function.uncurry u) ∧ (∀ t y, 0 ≤ u t y) ∧
      ∀ t ∈ Icc 0 T, u t =ᵐ[m] q t := by
  letI : IsProbabilityMeasure G.base := hg.probability
  have hd t ht := G.scale_density (hq t ht)
  obtain ⟨r,hm,hp,he⟩ := exists_jointly_measurable_density (p := fun s => G.scale (q s))
    (m := G.base) (t := T) (fun s hs => (hd s hs).measurable)
    (fun s hs => (hd s hs).nonneg) (fun s hs => (hd s hs).mass)
    (fun _ hA => hc.setwise G hA)
  refine ⟨fun t => G.restore (r t),(G.measurable.comp measurable_snd).mul hm,
    fun t y => mul_nonneg (G.positive y).le (hp t y),?_⟩
  intro t ht
  have hh := he t ht
  rw [Filter.EventuallyEq,G.ae_eq] at hh
  filter_upwards [hh] with y hy
  rw [Weighting.restore,hy,Weighting.scale,mul_div_cancel₀ _ (G.positive y).ne']

theorem paste_measurable {Z : Type*} [MeasurableSpace Z] {u : ℕ → ℝ × Y → Z}
    (h : ∀ n, Measurable (u n)) : Measurable fun w : ℝ × Y => u ⌈w.1⌉₊ w :=
  (measurable_from_prod_countable_right (f := Function.uncurry u) h).comp
    (measurable_fst.nat_ceil.prodMk measurable_id)

theorem joint_half_line [MeasurableSpace.CountablyGenerated Y] (hg : Density m G.g)
    (hq : ∀ t, 0 ≤ t → Density m (q t)) (hc : ∀ T, 0 ≤ T → weakContinuous m q T) :
    ∃ u : ℝ → Y → ℝ, Measurable (Function.uncurry u) ∧ (∀ t y, 0 ≤ u t y) ∧
      ∀ t, 0 ≤ t → u t =ᵐ[m] q t := by
  choose r hr hp he using fun n : ℕ => joint_interval hg
    (fun s (hs : s ∈ Icc 0 (n:ℝ)) => hq s hs.1) (hc _ (by positivity))
  exact ⟨fun s => r ⌈s⌉₊ s,paste_measurable (u := fun n => Function.uncurry (r n)) hr,
    fun _ _ => hp _ _ _,fun t ht => he _ t ⟨ht,Nat.le_ceil _⟩⟩

variable [Fintype J] [DecidableEq J] {R : ℝ → Rule m J} {hp : Density m p}

theorem ConvergesAt.congr {r : ℝ → Y → ℝ} {t : ℝ}
    (h : ConvergesAt R hp q t) (he : r t =ᵐ[m] q t)
    (hm : Measurable (r t)) (hn : ∀ y, 0 ≤ r t y) :
    ConvergesAt R hp r t := by
  refine ⟨⟨hm,hn,(integral_congr_ae he).trans h.1.mass⟩,?_⟩
  intro f hf
  erw [integral_congr_ae (he.mul (ae_eq_refl f))]
  exact h.2 f hf

theorem initial_converges {r : ℝ → Y → ℝ} (R : ℝ → Rule m J) (hp : Density m p)
    (he : r 0 = p) : ConvergesAt R hp r 0 := by
  rw [ConvergesAt,he]
  refine ⟨hp,?_⟩
  intro f hf
  simpa only [incoming,Rule.before_zero] using
    (tendsto_const_nhds (f := (refinement : Filter ℕ)) (x := ∫ y, p y * f y ∂m))

end
end JabinWang.JFA.Split
