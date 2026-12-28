import JabinWang.GradientUniform

/-!
# Classical first spatial derivatives of the closed Sobolev reference
-/

namespace JabinWang

open MeasureTheory Filter Set SobolevTrace
open scoped ENNReal Topology RealInnerProductSpace

namespace ContinuousGradient

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {j : Fin d}

open Morrey

theorem has_derivative (hv : TraceReference v T c) (hs : s ∈ Icc 0 T)
    (hM : 0 ≤ M) (h : Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M) (x : Cell d) :
    HasFDerivAt (v s) (differential v s x) x := by
  have hc : Continuous (v s) :=
    hv.continuous.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hs,trivial⟩)
  refine hasFDerivAt_of_tendstoUniformly (f := regularize (v s))
    (uniform_derivative hM h) ?_ ?_ x
  · intro n y
    exact ((smoothSeq_smooth (μ := volume) hc.locallyIntegrable (dyadicScale d n)).differentiable
      (by simp) y).hasFDerivAt
  · intro y
    exact (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (φ := smallBump (Cell d)) (smallBump_tendsto (Cell d)) hc y).comp (dyadicScale_tendsto d)

/-- The spatial derivative is a continuous function of both variables.
No classical derivative in the time variable is asserted. -/
theorem classical (hv : TraceReference v T c) (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc 0 T, Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M) :
    ContinuousOn (fun z : ℝ × Cell d => fderiv ℝ (v z.1) z.2) (Icc 0 T ×ˢ univ) ∧
      ∀ s ∈ Icc 0 T, ContDiff ℝ 1 (v s) ∧ ∀ j, cellPartial j (v s) = canonicalGrad v s j := by
  have hc := continuous_differential hv hM h
  have hd (s) (hs : s ∈ Icc 0 T) := has_derivative hv hs hM (h s hs)
  refine ⟨hc.congr (fun z hz => (hd z.1 hz.1 z.2).fderiv), fun s hs => ⟨?_, fun j => ?_⟩⟩
  · have he : Continuous (fun x : Cell d => (s,x)) := continuous_const.prodMk continuous_id
    have hd' := hc.comp_continuous he (fun _ => ⟨hs,trivial⟩)
    exact contDiff_one_iff_hasFDerivAt.mpr ⟨differential v s, hd', hd s hs⟩
  · funext x
    rw [cellPartial, (hd s hs x).fderiv, single]

theorem at_dimension (h : ClosedSobolevReference r v T c) :
    ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M := by
  simpa only [ENNReal.ofReal_natCast] using h.all ((d + 1 : ℕ) : ℝ) (by simp)

end ContinuousGradient

end JabinWang
