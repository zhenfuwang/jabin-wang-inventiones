import JabinWang.ExistenceTimeWeight
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration over the time triangle
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : ℝ} {a k : ℝ → ℝ}

theorem triangular (hk : IntegrableOn k (Ioc 0 T)) (ha : IntegrableOn a (Ioc 0 T)) :
    IntegrableOn (fun t => (∫ s in Ioc 0 t, k s) * a t) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, (∫ s in Ioc 0 t, k s) * a t) =
      ∫ s in Ioc 0 T, k s * (∫ t in Ioc s T, a t) := by
  let m := (volume : Measure ℝ).restrict (Ioc 0 T)
  let G := {z : ℝ × ℝ | z.1 < z.2}.indicator (fun z => k z.1 * a z.2)
  have hG : Integrable G (m.prod m) :=
    (Integrable.mul_prod hk ha).indicator (measurableSet_lt measurable_fst measurable_snd)
  have h₁ : (fun t => ∫ s, G (s,t) ∂m) =ᵐ[m] fun t => (∫ s in Ioc 0 t, k s) * a t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hset : Iio t ∩ Ioc 0 T = Ioo 0 t :=
      Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
    change (∫ s, (Iio t).indicator (fun x => k x * a t) s ∂m) = _
    rw [integral_indicator measurableSet_Iio]
    unfold m
    rw [Measure.restrict_restrict measurableSet_Iio, hset, integral_mul_const,
      integral_Ioc_eq_integral_Ioo]
  have h₂ : (fun s => ∫ t, G (s,t) ∂m) =ᵐ[m] fun s => k s * (∫ t in Ioc s T, a t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hset : Ioi s ∩ Ioc 0 T = Ioc s T :=
      Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hs.1.trans h.1,h.2⟩⟩
    change (∫ t, (Ioi s).indicator (fun x => k s * a x) t ∂m) = _
    rw [integral_indicator measurableSet_Ioi]
    unfold m
    rw [Measure.restrict_restrict measurableSet_Ioi, hset, integral_const_mul]
  refine ⟨hG.integral_prod_right.congr h₁, ?_⟩
  exact (integral_congr_ae h₁).symm.trans
    ((integral_integral_swap (f := fun s t => G (s,t)) hG).symm.trans (integral_congr_ae h₂))

theorem primitive_integrable (hk : IntegrableOn k (Ioc 0 T)) :
    IntegrableOn (fun t => ∫ s in Ioc 0 t, k s) (Ioc 0 T) := by
  simpa only [mul_one] using (triangular hk (a := fun _ => 1) (integrable_const _)).1

end JabinWang.Existence
