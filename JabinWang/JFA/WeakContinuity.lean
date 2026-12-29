import JabinWang.JFA.StrongVlasov
import JabinWang.AlmostEverywhereTime

/-!
# Continuity of test pairings

The trace formulation for the weak equation implies continuity of all
compact spatial test pairings. We avoid differentiating the time cutoff
by using the same test at every upper endpoint.
-/

namespace JabinWang.JFA
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  {m : Measure Y} [SigmaFinite m] {p : ℝ → Y → ℝ} {T : ℝ}
  {A : ℝ × Y → ℝ × Y} {c : ℝ × Y → ℝ}

/-- The weakly continuous representative, specified by smooth tests of
compact support in space. -/
def TestContinuity (m : Measure Y) (p : ℝ → Y → ℝ) (T : ℝ) : Prop :=
  ∀ ψ : Y → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ContinuousOn (fun t => ∫ z, ψ z ∂laws m p t) (Icc 0 T)

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem spatial_test_cutoff (hT : 0 ≤ T) {ψ : Y → ℝ} (hd : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) :
    ∃ φ : ℝ × Y → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ t ∈ Icc 0 T, ∀ y, φ (t,y) = ψ y := by
  let χ := bump ℝ (show 0 < T + 1 by positivity)
  refine ⟨fun w => χ w.1 * ψ w.2,(χ.contDiff.comp contDiff_fst).mul (hd.comp contDiff_snd),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (χ.hasCompactSupport.isCompact.prod hs.isCompact)
    intro w hw
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hw),subset_tsupport _ (right_ne_zero_of_mul hw)⟩
  · intro t ht y
    have hh : t ∈ closedBall (0:ℝ) χ.rIn := by
      rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans (le_add_of_nonneg_right zero_le_one)
    change χ t * ψ y = ψ y
    rw [χ.one_of_mem_closedBall hh,one_mul]

omit [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem WeakRule.continuousGlued {B : Boundary Y} (h : WeakRule m p T A c 1 B) (hp : DensityPath m p T)
    (hT : 0 ≤ T) {φ : ℝ × Y → ℝ} (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hG : B.Glued φ) :
    ContinuousOn (pairing m p φ) (Icc 0 T) := by
  have hi := (h.selected φ hd hs hG T (right_mem_Icc.mpr hT)).1
  have hw := hp.path hi hT
  have hc := intervalIntegral.continuousOn_primitive_interval' hw.time left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  refine ((continuousOn_const (c := pairing m p φ 0)).add hc).congr ?_
  intro t ht
  have h1 := (h.selected φ hd hs hG t ht).2
  rw [one_mul,(hp.restrict ht.2).integral (h.selected φ hd hs hG t ht).1 ht.1] at h1
  exact (sub_eq_iff_eq_add'.mp h1)

omit [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem WeakRule.continuous (h : WeakRule m p T A c 1) (hp : DensityPath m p T)
    (hT : 0 ≤ T) {φ : ℝ × Y → ℝ} (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ContinuousOn (pairing m p φ) (Icc 0 T) :=
  h.continuousGlued hp hT hd hs (Boundary.free_glued _)

omit [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem WeakRule.testContinuity (h : WeakRule m p T A c 1) (hp : DensityPath m p T)
    (hT : 0 ≤ T) : TestContinuity m p T := by
  intro ψ hd hs
  obtain ⟨φ,hφ,hc,he⟩ := spatial_test_cutoff hT hd hs
  refine (h.continuous hp hT hφ hc).congr fun t ht => ?_
  exact integral_congr_ae (ae_of_all _ fun y => (he t ht y).symm)

omit [BorelSpace Y] [FiniteDimensional ℝ Y] [SigmaFinite m] in
theorem TestContinuity.spatial (h : TestContinuity m p T) (hp : DensityPath m p T)
    {ψ : Y → ℝ} (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ContinuousOn (fun t => ∫ z, p t z * ψ z ∂m) (Icc 0 T) := by
  refine (h ψ hd hs).congr fun t ht => ?_
  exact ((hp.density t ht).integral _).symm

omit [SigmaFinite m] in
theorem TestContinuity.smoothAt [m.IsAddHaarMeasure] (h : TestContinuity m p T)
    (hp : DensityPath m p T) {r : ℝ} (hr : 0 < r) (x : Y) :
    ContinuousOn (fun t => JFA.smoothAt m hr (p t) x) (Icc 0 T) := by
  let χ := bump Y hr
  let ψ := fun y => χ.normed m (x-y)
  have hd : ContDiff ℝ ∞ (χ.normed m) := χ.contDiff_normed
  have hψ : ContDiff ℝ ∞ ψ := hd.comp (contDiff_const.sub contDiff_id)
  have hs : HasCompactSupport ψ :=
    (χ.hasCompactSupport_normed (μ := m)).comp_homeomorph (Homeomorph.subLeft x)
  refine (h.spatial hp hψ hs).congr fun t _ => ?_
  rw [smoothAt_eq]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end
end JabinWang.JFA
