import JabinWang.GradientMaximumPoint
import JabinWang.GradientClassical

/-!
# Attainment of the full space-time gradient norm on a compact cell
-/

namespace JabinWang

open MeasureTheory Filter Set SobolevTrace
open scoped ENNReal Topology RealInnerProductSpace

namespace ContinuousGradient

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {j : Fin d}

private theorem maximize {f : ℝ × Cell d → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hp : ∀ t ∈ Icc 0 T, ∀ b : Fin d → ℤ, Function.Periodic (fun x => f (t,x))
      (fun j => (b j : ℝ))) :
    ∃ s ∈ Icc 0 T, ∃ x ∈ Icc (0 : Cell d) 1, ∀ t ∈ Icc 0 T, ∀ y, f (t,y) ≤ f (s,x) := by
  have hk := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_Icc (a := (0 : Cell d)) (b := 1))
  obtain ⟨⟨s,x⟩,hsx,hm⟩ := hk.exists_isMaxOn
    ⟨(0,0),left_mem_Icc.mpr hT,left_mem_Icc.mpr zero_le_one⟩
    (hc.mono (fun z hz => ⟨hz.1,trivial⟩))
  refine ⟨s,hsx.1,x,hsx.2,fun t ht y => ?_⟩
  let u : Cell d := fun j => Int.fract (y j)
  have hu : u ∈ Icc (0 : Cell d) 1 :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  have he : u + (fun j => (⌊y j⌋ : ℝ)) = y := by
    ext j
    simp only [u,Pi.add_apply,Int.fract,sub_add_cancel]
  have hh : f (t,u + (fun j => (⌊y j⌋ : ℝ))) = f (t,u) := hp t ht (fun j => ⌊y j⌋) u
  rw [he] at hh
  rw [hh]
  exact hm (show (t,u) ∈ Icc 0 T ×ˢ Icc (0 : Cell d) 1 from ⟨ht,hu⟩)

theorem maximum_point (h : ClosedSobolevReference r v T c) (hT : 0 ≤ T) :
    ∃ s ∈ Icc 0 T, ∃ x ∈ Icc (0 : Cell d) 1,
      ∀ t ∈ Icc 0 T, ∀ y,
        vectorLength (canonicalGrad v t) y ≤ vectorLength (canonicalGrad v s) x := by
  obtain ⟨M,hM,hb⟩ := at_dimension h
  have hc := length_continuous h.toTraceReference hM hb
  exact maximize hT hc fun t ht => length_periodic (hb t ht)

/-- The bound read off the given measurable density is the exact maximum
of the distinguished gradient, including both time traces. -/
theorem attained (h : ClosedSobolevReference r v T c) (hT : 0 < T) :
    ∃ s ∈ Icc 0 T, ∃ x ∈ Icc (0 : Cell d) 1,
      gradientMaximum r T = ENNReal.ofReal (vectorLength (canonicalGrad v s) x) ∧
      ∀ t ∈ Icc 0 T, ∀ y,
        vectorLength (canonicalGrad v t) y ≤ vectorLength (canonicalGrad v s) x := by
  obtain ⟨s,hs,x,hx,hm⟩ := maximum_point h hT.le
  have he : gradientMaximum v T = gradientMaximum r T := by
    apply essSup_congr_ae
    filter_upwards [h.agree] with t ht
    rw [canonicalGrad_congr ht]
  refine ⟨s,hs,x,hx,?_,hm⟩
  rw [← he]
  obtain ⟨M,hM,hb⟩ := at_dimension h
  have hu := (length_le_iff h.toTraceReference hT hM hb
    (show 0 ≤ vectorLength (canonicalGrad v s) x from Real.sqrt_nonneg _)).mpr hm
  have ht : gradientMaximum v T ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hl := (length_le_iff h.toTraceReference hT hM hb ENNReal.toReal_nonneg).mp
    (ENNReal.ofReal_toReal ht).symm.le
  exact le_antisymm hu ((ENNReal.ofReal_le_ofReal (hl s hs x)).trans_eq (ENNReal.ofReal_toReal ht))

end ContinuousGradient

end JabinWang
