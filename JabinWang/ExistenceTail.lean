import JabinWang.ExistenceTriangle

/-!
# Transposing the production weight
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : ℝ} {k g : ℝ → ℝ}

namespace TimeWeight

theorem integrable (w : TimeWeight T) : IntegrableOn w.a (Ioc 0 T) :=
  (w.continuous.integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem mem (w : TimeWeight T) : MemLp w.a ∞ (volume.restrict (Ioc 0 T)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    w.continuous.continuousOn
  exact memLp_top_of_bound w.continuous.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hC _ (Ioc_subset_Icc_self ht))

theorem integrated_tail (w : TimeWeight T) (hk : IntegrableOn k (Ioc 0 T)) :
    (∫ s in Ioc 0 T, k s * w.tail s) =
      (∫ s in Ioc 0 T, k s) * w.b + (∫ t in Ioc 0 T, (∫ s in Ioc 0 t, k s) * w.a t) := by
  let m := (volume : Measure ℝ).restrict (Ioc 0 T)
  have ht : MemLp (fun s => w.tail s - w.b) ∞ m := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      (w.tail_continuous.sub (continuous_const (y := w.b))).continuousOn
    exact memLp_top_of_bound (w.tail_continuous.sub continuous_const).aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hC _ (Ioc_subset_Icc_self hs))
  have hh : Integrable (fun s => k s * (w.tail s - w.b)) m := Integrable.mul_of_top_left hk ht
  rw [(triangular hk w.integrable).2, ← integral_mul_const]
  have hi : (∫ s in Ioc 0 T, k s * ∫ t in Ioc s T, w.a t) =
      ∫ s in Ioc 0 T, k s * (w.tail s - w.b) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [tail, intervalIntegral.integral_of_le hs.2, add_sub_cancel_left]
  rw [hi, ← integral_add (Integrable.mul_const hk w.b) hh]
  exact integral_congr_ae <| ae_of_all _ fun _ => by ring

theorem expand (w : TimeWeight T) (hT : 0 ≤ T) (hg : IntegrableOn g (Ioc 0 T))
    (hk : IntegrableOn k (Ioc 0 T)) (S : ℝ) :
    (∫ s in Ioc 0 T, g s * w.a s) + (∫ s in Ioc 0 T, k s * w.tail s) - w.tail 0 * S =
      (∫ t in Ioc 0 T, (g t + (∫ s in Ioc 0 t, k s) - S) * w.a t) +
        w.b * ((∫ s in Ioc 0 T, k s) - S) := by
  have hi : IntegrableOn (fun t => g t * w.a t) (Ioc 0 T) :=
    Integrable.mul_of_top_left hg w.mem
  have hj := (triangular hk w.integrable).1
  rw [w.integrated_tail hk, tail, intervalIntegral.integral_of_le hT]
  simp only [sub_mul, add_mul]
  erw [integral_sub (Integrable.add hi hj) (Integrable.const_mul w.integrable S),
    integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hi hj]
  ring

end TimeWeight

end JabinWang.Existence
