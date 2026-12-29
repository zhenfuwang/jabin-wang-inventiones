import JabinWang.JFA.MovingTail

/-!
# Integrating a uniform moment bound in time
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} [SigmaFinite m]
  {p : ℝ → Y → ℝ} {T B : ℝ} {g : Y → ℝ}

theorem DensityPath.flow_bound (h : DensityPath m p T) (hT : 0 ≤ T)
    (hg : Measurable g) (hn : ∀ y, 0 ≤ g y)
    (hb : ∀ t ∈ Icc 0 T, Integrable g (laws m p t) ∧ (∫ y, g y ∂laws m p t) ≤ B) :
    Integrable (fun w => g w.2) (flow m p T) ∧ (∫ w, g w.2 ∂flow m p T) ≤ B * T := by
  let G := fun t : ℝ => ∫ y, g y ∂laws m p t
  have ha : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have he : G =ᵐ[volume.restrict (Icc 0 T)] fun t => ∫ y, p t y * g y ∂m := by
    filter_upwards [ha] with s hs
    exact (h.density s hs).integral _
  have hm : AEStronglyMeasurable G (volume.restrict (Icc 0 T)) := by
    have hi : Measurable (fun w : ℝ × Y => p w.1 w.2 * g w.2) :=
      h.measurable.mul (hg.comp measurable_snd)
    exact (hi.stronglyMeasurable.integral_prod_right' (ν := m)).aestronglyMeasurable.congr he.symm
  have hg' : IntervalIntegrable G volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    refine Integrable.of_bound hm B ?_
    filter_upwards [ha] with t ht
    unfold G
    rw [Real.norm_of_nonneg (integral_nonneg hn)]
    exact (hb t ht).2
  have hi : Integrable (fun w => g w.2) (flow m p T) :=
    h.of_nonneg (hg.comp measurable_snd) (fun _ => hn _) hT
      ⟨ha.mono fun _ hs => (hb _ hs).1,hg'⟩
  refine ⟨hi,?_⟩
  rw [h.integral hi hT,accumulated]
  have hu := intervalIntegral.integral_mono_ae_restrict hT hg'
    (intervalIntegrable_const (c := B)) (ha.mono fun t ht => (hb t ht).2)
  simpa only [G,Function.curry_apply,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,mul_comm T] using hu

end
end JabinWang.JFA
