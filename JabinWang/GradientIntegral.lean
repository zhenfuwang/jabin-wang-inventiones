import JabinWang.ReferenceSobolevClosed
import JabinWang.TorusMollifier

/-!
# Continuity of the smoothed gradient in time and space
-/

namespace JabinWang

open MeasureTheory Filter Set SobolevTrace
open scoped ENNReal Topology RealInnerProductSpace

namespace ContinuousGradient

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {j : Fin d}

/-- At a fixed scale, the derivative may be moved back to the periodic
mollifier. This gives a continuous integral involving only the density. -/
theorem integral (hp : 1 ≤ p) (h : Bounds v s p M) (j : Fin d) (n : ℕ) (x : Cell d) :
    smoothSeq volume (canonicalGrad v s j) n x =
      -∫ y, v s y * cellPartial j (torusMollifier d n) (y - x) ∂torusVolume d := by
  rw [smoothSeq_eq_torus ((h.gradient j).mem.integrable hp) (h.gradient j).periodic]
  have he := h.first j _ ((torusMollifier_test d n).shift (-x))
  rw [cellPartial_shift] at he
  simpa only [sub_eq_add_neg] using he

theorem translate (hv : TraceReference v T c) (hψ : PeriodicTest u) :
    ContinuousOn (fun z : ℝ × Cell d => ∫ y, v z.1 y * u (y - z.2) ∂torusVolume d)
      (Icc 0 T ×ˢ univ) := by
  obtain ⟨C,hC⟩ := hv.logBound
  obtain ⟨B,hB⟩ := hψ.bounded
  apply continuousOn_of_dominated (bound := fun _ => Real.exp C * B)
  · intro z hz
    exact ((hv.measurable hz.1).mul
      (hψ.1.continuous.measurable.comp (measurable_id.sub_const _))).aestronglyMeasurable
  · intro z hz
    have hres (y : Cell d) : ‖v z.1 y‖ ≤ Real.exp C := by
      have h := hv.pos hz.1 y
      rw [Real.norm_of_nonneg h.le, ← Real.log_le_iff_le_exp h]
      exact (le_abs_self _).trans (hC _ hz.1 y)
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul (hres y) (hB _) (norm_nonneg _) (Real.exp_pos _).le
  · exact integrable_const _
  · filter_upwards with y
    have hvy : ContinuousOn (fun z : ℝ × Cell d => v z.1 y) (Icc 0 T ×ˢ univ) :=
      hv.continuous.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun _ hz => ⟨hz.1, mem_univ _⟩)
    exact hvy.mul (hψ.1.continuous.comp (continuous_const.sub continuous_snd)).continuousOn

theorem smoothed (hv : TraceReference v T c) (hp : 1 ≤ p)
    (h : ∀ s ∈ Icc 0 T, Bounds v s p M) (j : Fin d) (n : ℕ) :
    ContinuousOn (fun z : ℝ × Cell d => smoothSeq volume (canonicalGrad v z.1 j) n z.2)
      (Icc 0 T ×ˢ univ) := by
  refine (translate hv ((torusMollifier_test d n).partial j)).neg.congr ?_
  exact fun z hz => integral hp (h z.1 hz.1) j n z.2

end ContinuousGradient

end JabinWang
