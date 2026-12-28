import JabinWang.DensityLogHessian
import JabinWang.TorusSlope

/-!
# Weighted score growth from a positive bounded density with bounded weak gradient
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

namespace Inviscid

theorem law_le_volume_ae (h : ∀ᵐ x ∂torusVolume d, u x ≤ B) :
    law u ≤ ENNReal.ofReal (max 1 B) • torusVolume d := by
  have he : law (fun x => min (u x) B) = law u := withDensity_congr_ae
    (h.mono fun _ hx => congrArg ENNReal.ofReal (min_eq_left hx))
  rw [← he]
  exact law_le_volume (fun _ => min_le_right _ _)

noncomputable def scoreRateFromDensity (d : ℕ) (c B C : ℝ) :=
  max 1 B * ((d : ℝ) * (c⁻¹ * C))

theorem scoreRateFromDensity_nonneg (d : ℕ) (B : ℝ) (hc : 0 < c) (hC : 0 ≤ C) :
    0 ≤ scoreRateFromDensity d c B C :=
  mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)

theorem weighted_score_of_gradient (hw : TorusW11 u s) (hC : 0 ≤ C)
    (hs : ∀ j, ∀ᵐ x ∂volume, |s j x| ≤ C)
    (hc : 0 < c) (hr : ∀ᵐ x ∂volume, u x ∈ Icc c B) :
    WeightedScoreSlice u (scoreRateFromDensity d c B C) := by
  have hl : TorusW11 (fun x => Real.log (u x)) (logFirst u s) :=
    hw.logarithm hC hs hc hr
  have hi : Integrable (scoreSum (logFirst u s)) (torusVolume d) :=
    integrable_finset_sum _ fun j _ => (hl.integrable_grad j).abs
  let A := (d : ℝ) * (c⁻¹ * C)
  have hA : 0 ≤ A := by unfold A; positivity
  have hg : LpGrowth (torusVolume d) (fun _ => A) A :=
    LpGrowth.of_bound measurable_const hA (fun _ => (abs_of_nonneg hA).le)
  have hb : LpGrowth (torusVolume d) (scoreSum (logFirst u s)) A := by
    apply hg.of_domination_ae hi.aemeasurable
    filter_upwards [ae_restrict_of_ae hr,ae_restrict_of_ae (ae_all_iff.mpr hs)] with x hx hy
    rw [abs_of_nonneg (scoreSum_nonneg _ _)]
    simpa only [scoreSum,A,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun j _ => logFirst_bound hc hx.1 (hy j)
  refine ⟨logFirst u s,hw.congr_ae (ae_eq_refl _) hw.periodic ?_ ?_,
    hb.of_measure_bound (le_max_left _ _) (law_le_volume_ae
      (ae_restrict_of_ae (hr.mono fun _ hx => hx.2)))⟩
  · intro j
    filter_upwards [hr] with x hx
    rw [logFirst,← mul_assoc,mul_inv_cancel₀ (hc.trans_le hx.1).ne',one_mul]
  exact fun j a x => congrArg₂ (· * ·) (hw.periodic a x) (hl.periodic_grad j a x)

end Inviscid
end JabinWang
