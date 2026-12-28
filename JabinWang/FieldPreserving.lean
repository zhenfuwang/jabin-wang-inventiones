import JabinWang.FieldCorrection
import JabinWang.PeriodicSmoothModel

/-!
# Regularizing only the solenoidal part of the drift
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace ContDiff
noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E}
  {V : Fin d → Cell d → ℝ} {φ : Cell d → ℝ}

namespace FieldCorrection

variable (h : BoundedDivergence F f e) (hv : FieldCorrection V f)

def coefficient (F : Cell d → E) (e : Fin d → E) (V : Fin d → Cell d → ℝ)
    (n : ℕ) (j : Fin d) (x : Cell d) :=
  V j x + smoothSeq volume (remainder F e V j) n x

include h hv

theorem smooth_remainder (n : ℕ) (j : Fin d) :
    PeriodicTest (smoothSeq volume (remainder F e V j) n) :=
  periodic_smoothing (integrable h hv j) (invariant h hv j) n

theorem smooth_solenoidal (n : ℕ) (hφ : PeriodicTest φ) :
    (∑ j, ∫ x, smoothSeq volume (remainder F e V j) n x * cellPartial j φ x ∂torusVolume d) =
      0 := by
  refine Eq.trans ?_ (solenoidal h hv (hφ.w11.test n))
  refine sum_congr rfl fun j _ => ?_
  rw [hφ.w11.test_grad,smoothSeq_torus_swap (integrable h hv j) (invariant h hv j)
    (hφ.partial j).integrable (hφ.partial j).2 n]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem coefficient_top (n : ℕ) (j : Fin d) :
    MemLp (coefficient F e V n j) ∞ (torusVolume d) :=
  (hv.bounded j).add ((smooth_remainder h hv n j).memLp _)

theorem coefficient_parts (n : ℕ) (hφ : PeriodicTest φ) :
    (∫ x, f x * φ x ∂torusVolume d) =
      -(∑ j, ∫ x, coefficient F e V n j x * cellPartial j φ x ∂torusVolume d) := by
  have he (j : Fin d) : (∫ x, coefficient F e V n j x * cellPartial j φ x ∂torusVolume d) =
      (∫ x, V j x * cellPartial j φ x ∂torusVolume d) +
      (∫ x, smoothSeq volume (remainder F e V j) n x * cellPartial j φ x ∂torusVolume d) := by
    simp only [coefficient,add_mul]
    exact integral_add ((hφ.partial j).integrable_mul_right ((hv.bounded j).integrable le_top))
      ((hφ.partial j).integrable_mul_right (smooth_remainder h hv n j).integrable)
  simp only [he,sum_add_distrib,smooth_solenoidal h hv n hφ,add_zero,hv.parts φ hφ]

theorem divergence (he : Orthonormal ℝ e) (n : ℕ) :
    BoundedDivergence (PeriodicFlow.smoothField e (coefficient F e V n)) f e := by
  have hm (j : Fin d) : Measurable (coefficient F e V n j) :=
    (hv.measurable j).add (smooth_remainder h hv n j).1.continuous.measurable
  have hp (j : Fin d) (a : Fin d → ℤ) :
      Function.Periodic (coefficient F e V n j) (fun i => (a i : ℝ)) :=
    (hv.periodic j a).add ((smooth_remainder h hv n j).2 a)
  have hs : StronglyMeasurable (PeriodicFlow.smoothField e (coefficient F e V n)) := by
    have hh (j : Fin d) (_ : j ∈ Finset.univ) : StronglyMeasurable
        (fun x => coefficient F e V n j x • e j) :=
      (hm j).stronglyMeasurable.smul stronglyMeasurable_const
    have hu := Finset.stronglyMeasurable_sum Finset.univ hh
    rw [show PeriodicFlow.smoothField e (coefficient F e V n) =
      ∑ j, (fun x => coefficient F e V n j x • e j) by
        funext x
        simp [PeriodicFlow.smoothField,Finset.sum_apply]]
    exact hu
  refine ⟨hs,fun a x => sum_congr rfl fun j _ => congrArg (· • e j) (hp j a x),
    h.div_measurable,h.div_periodic,h.div_mem,fun ψ hψ => ?_⟩
  have hc (x j) : ⟪PeriodicFlow.smoothField e (coefficient F e V n) x,e j⟫ =
      coefficient F e V n j x :=
    congrFun (PeriodicFlow.smooth_component he (coefficient F e V n) j) x
  simp only [hc]
  have hi (j : Fin d) (_ : j ∈ Finset.univ) := (hψ.partial j).integrable_mul_right
    ((coefficient_top h hv n j).integrable le_top)
  exact ⟨integrable_finset_sum _ hi,by
    rw [integral_finset_sum _ hi]
    exact coefficient_parts h hv n hψ⟩

end FieldCorrection

end

end JabinWang
