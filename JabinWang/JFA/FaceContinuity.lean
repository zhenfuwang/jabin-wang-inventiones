import JabinWang.JFA.FaceCutoff
import JabinWang.JFA.WeakContinuity

/-!
# Weak continuity on the cell including the endpoint times

Use smooth interior tests to obtain lower semicontinuity against every
bounded nonnegative smooth function. Conservation of mass converts
this one-sided assertion to continuity even for tests whose values
differ on opposite faces.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  {m : Measure Y} [SigmaFinite m] {p : ℝ → Y → ℝ} {T : ℝ} {B : Boundary Y}
  {A : ℝ × Y → ℝ × Y} {c : ℝ × Y → ℝ}
  (h : WeakRule m p T A c 1 B) (hp : DensityPath m p T) (hT : 0 ≤ T)

include h hp hT

omit [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem WeakRule.interior_continuity {O : Set Y}
    (hi : ∀ x y, B.rel x y → x ≠ y → x ∉ O ∧ y ∉ O)
    {ψ : Y → ℝ} (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (hv : ∀ y ∉ O, ∀ᶠ z in 𝓝 y, ψ z = 0) :
    ContinuousOn (fun t => ∫ y, ψ y ∂laws m p t) (Icc 0 T) := by
  let χ := bump ℝ (show 0 < T + 1 by positivity)
  let φ (w : ℝ × Y) := χ w.1 * ψ w.2
  have hd' : ContDiff ℝ ∞ φ := (χ.contDiff.comp contDiff_fst).mul (hd.comp contDiff_snd)
  have hs' : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (χ.hasCompactSupport.isCompact.prod hs.isCompact)
    intro w hw
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hw),subset_tsupport _ (right_ne_zero_of_mul hw)⟩
  have hg : B.Glued φ := by
    refine Boundary.glued_interior hi ?_
    intro y hy t
    filter_upwards [(continuous_snd.tendsto (t,y)).eventually (hv y hy)] with w hw
    simp [φ,hw]
  refine (h.continuousGlued hp hT hd' hs' hg).congr fun t ht => ?_
  have hh : t ∈ closedBall (0:ℝ) χ.rIn := by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans (le_add_of_nonneg_right zero_le_one)
  simp [pairing,φ,χ.one_of_mem_closedBall hh]

variable (hi : B.Interior m)
include hi

theorem WeakRule.lower {ψ : Y → ℝ} (hd : ContDiff ℝ ∞ ψ)
    {C : ℝ} (hb : ∀ y, ψ y ∈ Icc (0 : ℝ) C) :
    LowerSemicontinuousOn (fun t => ∫ y, ψ y ∂laws m p t) (Icc 0 T) := by
  obtain ⟨O,ho,hm,hbdy⟩ := hi
  obtain ⟨χ,hχ,hc,hu,hv,hl⟩ := face_cutoff ho
  let F (n : ℕ) (s : ℝ) := ∫ y, χ n y * ψ y ∂laws m p s
  have hi (s) (hs : s ∈ Icc 0 T) : Integrable ψ (laws m p s) := by
    haveI : IsProbabilityMeasure (laws m p s) := (hp.density s hs).probability
    exact Integrable.of_bound hd.continuous.aestronglyMeasurable C
      (ae_of_all _ fun y => (Real.norm_of_nonneg (hb y).1).trans_le (hb y).2)
  have hle (n : ℕ) (y) : χ n y * ψ y ≤ ψ y :=
    mul_le_of_le_one_left (hb y).1 (hu n y).2
  have hnorm (n : ℕ) (y) : ‖χ n y * ψ y‖ ≤ ψ y :=
    (Real.norm_of_nonneg (mul_nonneg (hu n y).1 (hb y).1)).trans_le (hle n y)
  have hmc (n : ℕ) : Continuous (fun y => χ n y * ψ y) :=
    (hχ n).continuous.mul hd.continuous
  intro t ht a ha
  have hac : laws m p t ≪ m := withDensity_absolutelyContinuous _ _
  have htend : Tendsto (fun n => F n t) atTop (𝓝 (∫ y, ψ y ∂laws m p t)) := by
    refine tendsto_integral_of_dominated_convergence ψ (fun n => (hmc n).aestronglyMeasurable)
      (hi t ht) (fun n => ae_of_all _ (hnorm n)) ?_
    filter_upwards [hac.ae_le hm] with y hy
    simpa using (hl y hy).mul_const (ψ y)
  obtain ⟨n,hn⟩ := (htend.eventually (lt_mem_nhds ha)).exists
  have hf : ContinuousOn (F n) (Icc 0 T) :=
    h.interior_continuity hp hT hbdy ((hχ n).mul hd) (hc n).mul_right
      (fun y hy => (hv n y hy).mono fun _ hz => by simp [hz])
  filter_upwards [self_mem_nhdsWithin,(hf t ht).eventually (lt_mem_nhds hn)] with s hs hu'
  exact hu'.trans_le (integral_mono ((hi s hs).mono' (hmc n).aestronglyMeasurable
    (ae_of_all _ (hnorm n))) (hi s hs) (hle n))

theorem WeakRule.cellContinuity : TestContinuity m p T := by
  intro ψ hd hs
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hd.continuous
  have hb y := abs_le.mp (show |ψ y| ≤ C from hC y)
  have hu := h.lower hp hT hi (contDiff_const.add hd : ContDiff ℝ ∞ (fun y => C + ψ y))
    (C := C + C) (fun y => ⟨by linarith [(hb y).1],by linarith [(hb y).2]⟩)
  have hv := h.lower hp hT hi (contDiff_const.sub hd : ContDiff ℝ ∞ (fun y => C - ψ y))
    (C := C + C) (fun y => ⟨by linarith [(hb y).2],by linarith [(hb y).1]⟩)
  have he (t) (ht : t ∈ Icc 0 T) :
      (∫ y, C + ψ y ∂laws m p t) = C + ∫ y, ψ y ∂laws m p t := by
    haveI : IsProbabilityMeasure (laws m p t) := (hp.density t ht).probability
    rw [integral_add (integrable_const _) (hd.continuous.integrable_of_hasCompactSupport hs)]
    simp
  have he' (t) (ht : t ∈ Icc 0 T) :
      (∫ y, C - ψ y ∂laws m p t) = C - ∫ y, ψ y ∂laws m p t := by
    haveI : IsProbabilityMeasure (laws m p t) := (hp.density t ht).probability
    rw [integral_sub (integrable_const _) (hd.continuous.integrable_of_hasCompactSupport hs)]
    simp
  rw [continuousOn_iff_lower_upperSemicontinuousOn]
  constructor
  · intro t ht a ha
    filter_upwards [self_mem_nhdsWithin,hu t ht (C+a)
      (by simp only [he t ht]; linarith)] with s hs hx
    simp only [he s hs] at hx
    linarith
  · intro t ht a ha
    filter_upwards [self_mem_nhdsWithin,hv t ht (C-a)
      (by simp only [he' t ht]; linarith)] with s hs hx
    simp only [he' s hs] at hx
    linarith

end
end JabinWang.JFA
