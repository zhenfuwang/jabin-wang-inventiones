import JabinWang.DensityLogGrowth

/-!
# The growth rate of the logarithmic Hessian under the density law
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

namespace Inviscid

noncomputable def logRateFromDensity (d : ℕ) (c B C R : ℝ) :=
  max 1 B * (d * (d * (c⁻¹ * R + C * ((c^2)⁻¹ * C))))

theorem logRateFromDensity_nonneg (d : ℕ) (B : ℝ) (hc : 0 < c)
    (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ logRateFromDensity d c B C R :=
  mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)

theorem hessSize_log_bound {x : Cell d} (hc : 0 < c) (hl : c ≤ u x)
    (hb : ∀ j, |s j x| ≤ C) (he : ∀ j i, |H j i x| ≤ f x) :
    |hessSize (logRow u s H) x| ≤
      d * (d * (c⁻¹ * f x + C * ((c^2)⁻¹ * C))) := by
  let Z := c⁻¹ * f x + C * ((c^2)⁻¹ * C)
  have h (j i) : |logRow u s H j i x| ≤ Z :=
    (logRow_bound hc hl hb H j i).trans
      (add_le_add (mul_le_mul_of_nonneg_left (he j i) (by positivity)) le_rfl)
  unfold hessSize
  rw [abs_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Z] using
    sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun i _ => h j i

theorem weighted_log_of_hessian (hw : TorusWeakHessian u s H) (hC : 0 ≤ C)
    (hs : ∀ j, ∀ᵐ x ∂volume, |s j x| ≤ C)
    (hc : 0 < c) (hr : ∀ᵐ x ∂volume, u x ∈ Icc c B)
    (he : ∀ j i x, |H j i x| ≤ f x) (hf : LpGrowth (torusVolume d) f R) :
    LogHessianSlice u (logRateFromDensity d c B C R) := by
  have hl := hw.logarithm hC hs hc hr
  have hi : Integrable (hessSize (logRow u s H)) (torusVolume d) :=
    integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun i _ =>
      ((hl.rows j).integrable_grad i).abs
  have h := (hf.const_mul (inv_nonneg.mpr hc.le)).add_const
    (show 0 ≤ C * ((c^2)⁻¹ * C) by positivity)
  have hd := Nat.cast_nonneg (α := ℝ) d
  have hL := law_le_volume_ae (ae_restrict_of_ae (hr.mono fun _ hx => hx.2))
  refine ⟨_,_,hl.gradient,hl.rows,LpGrowth.of_measure_bound ?_ (le_max_left _ _) hL⟩
  refine ((h.const_mul hd).const_mul hd).of_domination_ae hi.aemeasurable ?_
  filter_upwards [ae_restrict_of_ae hr,ae_restrict_of_ae (ae_all_iff.mpr hs)] with x hx hy
  exact hessSize_log_bound hc hx.1 hy (fun j i => he j i x)

end Inviscid
end JabinWang
