import JabinWang.JFA.SliceTests

/-!
# Compactness along moving observation times

A bound of order the time step on the jumps suffices. The limiting
pairings are Lipschitz for smooth tests, and the uniform entropy
bound extends continuity and convergence to bounded measurable tests.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped ENNReal Topology
variable {T t : ℝ}

/-- A uniform convergence criterion for the fixed refinement filter. -/
theorem uniform_of_times {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T))
    (ht : ∀ s : ℕ → ℝ, (∀ n, s n ∈ Icc 0 T) →
      ∀ t ∈ Icc 0 T, Tendsto s (refinement : Filter ℕ) (𝓝 t) →
      Tendsto (fun n => F n (s n)) (refinement : Filter ℕ) (𝓝 (f t))) :
    TendstoUniformlyOn F f (refinement : Filter ℕ) (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  by_contra h
  have hbad := Ultrafilter.eventually_not.mpr h
  push Not at hbad
  classical
  let P := fun n t => t ∈ Icc 0 T ∧ ε ≤ dist (f t) (F n t)
  let s (n : ℕ) := if h : ∃ t, P n t then Exists.choose h else 0
  have hs (n) : s n ∈ Icc 0 T := by
    unfold s
    split
    · rename_i h'
      exact (Exists.choose_spec h').1
    exact left_mem_Icc.mpr hT
  obtain ⟨t,hm,hl⟩ := isCompact_Icc.ultrafilter_le_nhds' (refinement.map s)
    (show ∀ᶠ n in (refinement : Filter ℕ), s n ∈ Icc 0 T from Eventually.of_forall hs)
  have ha := (hc t hm).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨show Tendsto s (refinement : Filter ℕ) (𝓝 t) from hl,Eventually.of_forall hs⟩)
  have hb := ha.dist (ht s hs t hm hl)
  rw [dist_self] at hb
  obtain ⟨n,hn,hlt⟩ := (hbad.and (hb.eventually (gt_mem_nhds hε))).exists
  have h' : ∃ t, P n t := hn
  exact (Exists.choose_spec h').2.not_gt (by simpa only [Function.comp_apply,s,dif_pos h'] using hlt)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [BorelSpace Y] [FiniteDimensional ℝ Y] {m : Measure Y} {B : Boundary Y}
    {G : Weighting m} {E L : ℝ} {p : ℝ → Y → ℝ} {u : ℕ → ℝ → Y → ℝ}

def weakContinuous (m : Measure Y) (p : ℝ → Y → ℝ) (T : ℝ) :=
  ∀ f : Y → ℝ, MemLp f ∞ m → ContinuousOn (fun t => observe m (p t) f) (Icc 0 T)

def weakUniform (m : Measure Y) (u : ℕ → ℝ → Y → ℝ) (p : ℝ → Y → ℝ) (T : ℝ) :=
  ∀ f : Y → ℝ, MemLp f ∞ m →
    TendstoUniformlyOn (fun n t => observe m (u n t) f) (fun t => observe m (p t) f)
      (refinement : Filter ℕ) (Icc 0 T)

theorem trace_continuous (hi : B.Interior m) (hg : Density m G.g)
    (hp : ∀ t ∈ Icc 0 T, Slice G (p t) E L)
    (hc : ∀ φ, Static B φ → ContinuousOn (fun t => observe m (p t) φ) (Icc 0 T)) :
    weakContinuous m p T := by
  intro f hf
  rw [continuousOn_iff_continuous_restrict,continuous_iff_continuousAt]
  intro t
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hU
  have h : Weak m U (fun s : Icc 0 T => p s) (p t) := by
    refine trace_weak hi hg (fun s => hp s s.property) (hp t t.property).toDensity ?_
    intro φ hφ
    exact ((continuousOn_iff_continuous_restrict.mp (hc φ hφ)).tendsto t).mono_left hU
  exact h f hf

theorem trace_uniform (hi : B.Interior m) (hg : Density m G.g) (hT : 0 ≤ T)
    (hu : ∀ n t, t ∈ Icc 0 T → Slice G (u n t) E L)
    (hp : ∀ t ∈ Icc 0 T, Density m (p t)) (hc : weakContinuous m p T)
    (ht : ∀ s : ℕ → ℝ, (∀ n, s n ∈ Icc 0 T) →
      ∀ t ∈ Icc 0 T, Tendsto s (refinement : Filter ℕ) (𝓝 t) →
      ∀ φ, Static B φ → Tendsto (fun n => observe m (u n (s n)) φ)
        (refinement : Filter ℕ) (𝓝 (observe m (p t) φ))) :
    weakUniform m u p T := by
  intro f hf
  refine uniform_of_times hT (hc f hf) fun s hs t h hm => ?_
  exact trace_weak hi hg (fun n => hu n _ (hs n)) (hp t h) (ht s hs t h hm) f hf

end
end JabinWang.JFA.Split
