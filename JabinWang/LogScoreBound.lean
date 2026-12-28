import JabinWang.Theorem1W1MarginalFisher
import JabinWang.InviscidSmoothLog

/-!
# The essential Euclidean bound on the spatial log gradient in Lemma 2
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder

/-- The only part of the log norm used in (31). This is stated as an
essential bound so the best constant can also be used. -/
def LogScoreBound (r : ℝ → Cell d → ℝ) (T M : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂torusVolume d,
    ∑ j, (canonicalGrad r s j x / r s x) ^ 2 ≤ M ^ 2

theorem ScoreSlab.log_bound (h : ScoreSlab r T c C) (hc : 0 < c) :
    LogScoreBound r T (Real.sqrt d * (C / c)) := by
  filter_upwards [h.bounded,h.lower] with t ht hl
  filter_upwards [ht,hl] with x hx hlow
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  refine (Finset.sum_le_sum (fun j _ => ?_ : ∀ j ∈ Finset.univ,
    (canonicalGrad r t j x / r t x) ^ 2 ≤ (C / c) ^ 2)).trans_eq ?_
  · rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_div, abs_of_pos (hc.trans_le hlow)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hc hlow).trans
      (div_le_div_of_nonneg_right (hx j) hc.le)
  simp

theorem LogScoreBound.particle (h : LogScoreBound r T M)
    (hm : Measurable (Function.uncurry r)) (he : Orthonormal ℝ e)
    (q : ℝ → (Fin N → Cell d) → ℝ) (hs : s ∈ Icc 0 T) (i : Fin N) :
    ∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) q s,
      ‖canonicalScore N e r i z‖ ^ 2 ≤ M ^ 2 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have hb := (canonicalScore_stronglyMeasurable e hm i).norm.measurable.pow_const 2
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hb measurable_const)).mpr ?_
  rw [restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) h]
    with t ht
  have ha := (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving
  filter_upwards [ha.ae ht] with x hx
  exact (power_eq he (fun a j y => canonicalGrad r a j y / r a y) (t,x i)).trans_le hx

theorem LogScoreBound.energy (h : LogScoreBound r T M)
    (hm : Measurable (Function.uncurry r)) (he : Orthonormal ℝ e)
    (hq : ProbabilityData q T) (hs : s ∈ Icc 0 T) (hN : 0 < N) :
    scoreEnergy (particleLaw (Measure.pi fun _ => torusVolume d) q s)
      (canonicalScore N e r) / N ≤ s * M ^ 2 := by
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) q s
  haveI : IsFiniteMeasure μ := hq.spacetime_finite hs.2
  have hi (i : Fin N) : (∫ z, ‖canonicalScore N e r i z‖ ^ 2 ∂μ) ≤ s * M ^ 2 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const (μ := μ) (M ^ 2)) (h.particle hm he q hs i)).trans_eq ?_
    rw [integral_const,measureReal_def, hq.spacetime_mass hs.2, ENNReal.toReal_ofReal hs.1]
    rfl
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ) < N)).mpr
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans_eq ?_
  simp [mul_comm]
end JabinWang
