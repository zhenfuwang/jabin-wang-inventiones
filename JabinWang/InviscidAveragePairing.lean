import JabinWang.InviscidAverageTime
import JabinWang.PeriodicParts

/-!
# Pairing a time average with a spatial test

Local integrability on the Euclidean cover suffices for every
finite time interval over the cell. The averaging length is positive.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set

variable {d : ℕ} {p : ℝ × Cell d → ℝ} {ψ : Cell d → ℝ} {h : ℝ}

noncomputable abbrev cellWindow (d : ℕ) (q u : ℝ) :=
  (volume.restrict (Ioc q u)).prod (torusVolume d)

theorem window_integrable (hp : LocallyIntegrable p (cellTimeVolume d)) (q u : ℝ) :
    Integrable p (cellWindow d q u) := by
  have hk := (isCompact_Icc (a := q) (b := u)).prod
    (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := 1))
  refine (hp.integrableOn_isCompact hk).integrable.mono_measure ?_
  rw [cellWindow, torusVolume, Measure.prod_restrict]
  exact Measure.restrict_mono
    (prod_mono Ioc_subset_Icc_self (pi_mono fun _ _ => Ico_subset_Icc_self)) le_rfl

theorem window_pair (hp : LocallyIntegrable p (cellTimeVolume d)) (hψ : PeriodicTest ψ)
    (q u : ℝ) : Integrable (fun z => p z * ψ z.2) (cellWindow d q u) := by
  obtain ⟨A, ha⟩ := hψ.bounded
  exact (window_integrable hp q u).mul_of_top_left (memLp_top_of_bound
    (hψ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable A
    (ae_of_all _ fun z => ha z.2))

theorem average_eq_interval (p : ℝ × Cell d → ℝ) (q h : ℝ) (x : Cell d) :
    timeAverage h p (q, x) = h⁻¹ * ∫ u in q..q+h, p (u, x) := by
  simp only [timeAverage, intervalIntegral.integral_comp_add_left (fun t => p (t, x)), add_zero]

theorem average_integrable (hp : LocallyIntegrable p (cellTimeVolume d)) (hh : 0 < h)
    (q : ℝ) : Integrable (fun x => timeAverage h p (q, x)) (torusVolume d) := by
  have hq : q ≤ q + h := le_add_of_nonneg_right hh.le
  simp only [average_eq_interval, intervalIntegral.integral_of_le hq]
  exact (window_integrable hp q (q+h)).integral_prod_right.const_mul _

theorem average_pair (hp : LocallyIntegrable p (cellTimeVolume d)) (hψ : PeriodicTest ψ)
    (hh : 0 < h) (q : ℝ) :
    (∫ x, timeAverage h p (q, x) * ψ x ∂torusVolume d) =
      h⁻¹ * ∫ u in q..q+h, ∫ x, p (u, x) * ψ x ∂torusVolume d := by
  have hq : q ≤ q + h := le_add_of_nonneg_right hh.le
  have hi := window_pair hp hψ q (q+h)
  simp only [average_eq_interval, intervalIntegral.integral_of_le hq, mul_assoc,
    ← integral_mul_const, integral_const_mul]
  symm
  exact congrArg (h⁻¹ * ·) (integral_integral_swap hi)

theorem quotient_pair (hp : Continuous p) (hψ : PeriodicTest ψ) (q h : ℝ) :
    (∫ x, timeQuotient h p (q, x) * ψ x ∂torusVolume d) =
      h⁻¹ * ((∫ x, p (q+h, x) * ψ x ∂torusVolume d) -
        ∫ x, p (q, x) * ψ x ∂torusVolume d) := by
  have hi (s : ℝ) : Integrable (fun x => p (s, x) * ψ x) (torusVolume d) := by
    refine hψ.integrable_mul_right ?_
    have hc : Continuous (fun x => p (s, x)) := by fun_prop
    have hloc : LocallyIntegrable (fun x => p (s, x)) volume := hc.locallyIntegrable
    refine (hloc.integrableOn_isCompact (isCompact_univ_pi
      (fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := 1)))).integrable.mono_measure ?_
    exact Measure.restrict_mono (pi_mono fun _ _ => Ico_subset_Icc_self) le_rfl
  simp only [timeQuotient, mul_assoc, sub_mul, integral_const_mul, integral_sub (hi _) (hi _)]

end JabinWang.Inviscid
