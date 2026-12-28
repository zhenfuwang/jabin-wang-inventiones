import JabinWang.ReferenceVersion
import JabinWang.EssentialTrace
import JabinWang.TestGradient

/-!
# Approaching any time by good slices of a continuous reference
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace SobolevTrace

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

/-- Full-measure sets of times approach both endpoints from within the
interval. No choice of the original values at exceptional times enters. -/
theorem sequence {P : ℝ → Prop} (hT : 0 < T) (hs : s ∈ Icc 0 T)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), P t) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Icc 0 T ∧ P (t n)) ∧ Tendsto t atTop (𝓝 s) := by
  letI := traceFilter_neBot hT hs
  have ht : Tendsto id (traceFilter T s) (𝓝 s) := tendsto_id.mono_left inf_le_left
  have he : ∀ᶠ t in traceFilter T s, t ∈ Icc 0 T ∧ P t :=
    ((ae_restrict_mem measurableSet_Icc).and h).filter_mono inf_le_right
  exact mem_closure_iff_seq_limit.mp
    (mem_closure_of_tendsto (s := {t | t ∈ Icc 0 T ∧ P t}) ht he)

variable {t : ℕ → ℝ}

theorem at_point (hv : TraceReference v T c) (hs : s ∈ Icc 0 T)
    (ht : ∀ n, t n ∈ Icc 0 T) (hl : Tendsto t atTop (𝓝 s)) (x : Cell d) :
    Tendsto (fun n => v (t n) x) atTop (𝓝 (v s x)) := by
  have h : Tendsto (fun n => (t n,x)) atTop (𝓝[Icc 0 T ×ˢ (univ : Set (Cell d))] (s,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun n => ⟨ht n, mem_univ _⟩⟩
  exact (hv.continuous (s,x) ⟨hs, mem_univ _⟩).tendsto.comp h

theorem testing (hv : TraceReference v T c) (hs : s ∈ Icc 0 T)
    (ht : ∀ n, t n ∈ Icc 0 T) (hl : Tendsto t atTop (𝓝 s))
    {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) :
    Tendsto (fun n => ∫ x, v (t n) x * ψ x ∂torusVolume d) atTop
      (𝓝 (∫ x, v s x * ψ x ∂torusVolume d)) := by
  obtain ⟨C,hC⟩ := hv.logBound
  refine tendsto_integral_of_dominated_convergence (fun x => Real.exp C * ‖ψ x‖)
    (fun n => ((hv.measurable (ht n)).mul hψ.1.continuous.measurable).aestronglyMeasurable)
    (((hψ.memLp 1).integrable le_rfl).norm.const_mul _) ?_
    (ae_of_all _ fun x => (at_point hv hs ht hl x).mul_const _)
  intro n
  refine ae_of_all _ fun x => ?_
  have hp := hv.pos (ht n) x
  have hlog := (le_abs_self _).trans (show |Real.log (v (t n) x)| ≤ C from hC _ (ht n) _)
  rw [norm_mul, Real.norm_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp hp).mp hlog) (norm_nonneg _)

end SobolevTrace

end JabinWang
