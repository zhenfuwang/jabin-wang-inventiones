import JabinWang.InviscidAverageGradient
import JabinWang.TimeAverageMoment

/-!
# A weak heat equation on each shorter time interval

A balance tested only against fixed smooth periodic functions yields
the weak divergence of the averaged spatial gradient. Forward averages
are used only when both endpoints lie in the original time interval.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ENNReal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Cell d → E}
  {p b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {c B C R h σ s t : ℝ}

structure SourceControl (F : Cell d → E) (b : ℝ × Cell d → ℝ) (R : ℝ) : Prop where
  measurable : Measurable b
  locally_integrable : LocallyIntegrable b (cellTimeVolume d)
  bound : ∀ᵐ z ∂cellTimeVolume d, ‖b z‖ ≤ R * (1 + ‖F z.2‖)

theorem SourceControl.average (hb : SourceControl F b R) (hh : 0 < h) (s : ℝ) :
    SourceBound F (timeAverage h b) R s :=
  ⟨timeAverage_measurable hb.measurable h,
    (cellSlab_ac d s).ae_le (timeAverage_mono_bound
      (b := fun x => R * (1 + ‖F x‖)) hb.bound hh)⟩

def HeatBalance (p b : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) (σ t : ℝ) : Prop :=
  ∀ ψ, PeriodicTest ψ → ∀ q u, 0 ≤ q → q ≤ u → u ≤ t →
    (∫ x, p (u, x) * ψ x ∂torusVolume d) - (∫ x, p (q, x) * ψ x ∂torusVolume d) =
      (∫ v in q..u, ∫ x, b (v, x) * ψ x ∂torusVolume d) -
      σ * ∑ j, ∫ v in q..u, ∫ x, g v j x * cellPartial j ψ x ∂torusVolume d

theorem HeatBalance.slice (hbal : HeatBalance p b g σ t) (hr : RegularDensity p g c B C)
    (hb : SourceControl F b R) (hh : 0 < h) {q : ℝ} (hq : 0 ≤ q) (hu : q+h ≤ t) :
    CellDivergence (fun j x => σ * averageGradient h g q j x)
      (fun x => timeQuotient h p (q, x) - timeAverage h b (q, x)) := by
  have hs := (hr.average hh).slices q
  have ha : Integrable (fun x => timeQuotient h p (q, x)) (torusVolume d) :=
    (integrable_const _).mono'
      ((quotient_continuous hr.continuous h).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x => timeQuotient_bound hr.bounded h (q, x))
  have hi := average_integrable hb.locally_integrable hh q
  refine ⟨fun j => measurable_const.mul (hs.measurable j),
    ((quotient_continuous hr.continuous h).measurable.sub
      (timeAverage_measurable hb.measurable h)).comp (measurable_const.prodMk measurable_id),
    fun j => (memLp_top_of_bound (hs.measurable j).aestronglyMeasurable
      C (ae_of_all _ (hs.bound j))).const_mul σ, ha.sub hi, ?_⟩
  intro ψ hψ
  simp only [sub_mul, integral_sub (hψ.integrable_mul_right ha) (hψ.integrable_mul_right hi),
    quotient_pair hr.continuous hψ, average_pair hb.locally_integrable hψ hh,
    hbal ψ hψ q (q+h) hq (le_add_of_nonneg_right hh.le) hu]
  have he (j) : (∫ x, σ * averageGradient h g q j x * cellPartial j ψ x ∂torusVolume d) =
      σ * (h⁻¹ * ∫ v in q..q+h, ∫ x, g v j x * cellPartial j ψ x ∂torusVolume d) := by
    simp only [mul_assoc, integral_const_mul, averageGradient,
      average_pair (hr.local_grad j) (hψ.partial j) hh]
  simp only [he, ← mul_sum]
  ring

theorem HeatBalance.average (hbal : HeatBalance p b g σ t) (hr : RegularDensity p g c B C)
    (hb : SourceControl F b R) (hh : 0 < h) (hs : s+h ≤ t) :
    WeakHeat σ (averageGradient h g) (timeQuotient h p) (timeAverage h b) C s := by
  have ht := hr.averaged_test hh
  refine WeakHeat.of_path ht.time_measurable (timeAverage_measurable hb.measurable h)
    ⟨fun j => measurable_const.mul (ht.measurable j), ?_, ?_⟩
  · intro q _ j x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ht.bound j q x) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    exact hbal.slice hr hb hh hq.1 ((add_le_add_right hq.2 h).trans hs)

end JabinWang.Inviscid
