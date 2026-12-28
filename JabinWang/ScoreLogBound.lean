import JabinWang.ScoreMeanBound

/-!
# The score supremum from the weighted logarithmic Hessian
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

def momentScoreBound (d : ℕ) (c M : ℝ) :=
  2 * weakConstant d (max 1 (1/c) * M)

theorem momentScoreBound_nonneg (d : ℕ) (c : ℝ) (hM : 0 ≤ M) :
    0 ≤ momentScoreBound d c M :=
  mul_nonneg zero_le_two (weakConstant_pos _ (mul_nonneg
    (zero_le_one.trans (le_max_left _ _)) hM)).le

/-- The mean of a periodic derivative is zero. Integrating the
one-sided bound in Lemma 5 therefore bounds the derivative itself,
uniformly in its second argument. -/
theorem LogHessianSlice.representatives (hh : LogHessianSlice p M)
    (hM : 0 ≤ M) (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ p x) :
    ∃ s H, TorusW11 (fun x => Real.log (p x)) s ∧ (∀ j, Continuous (s j)) ∧
      (∀ j, TorusW11 (s j) (H j)) ∧ LpGrowth (torusVolume d) (hessSize H) (max 1 (1/c) * M) ∧
      ∀ j x, |s j x| ≤ momentScoreBound d c M := by
  obtain ⟨s,H,hs,hH,hg⟩ := hh
  have ht : PeriodicGrowth (hessSize H) (max 1 (1/c) * M) :=
    ⟨hessSize_periodic hH, mul_nonneg (zero_le_one.trans (le_max_left _ _)) hM,
      hg.of_measure_bound (le_max_left _ _) (volume_le_law_ae hc hl)⟩
  have hf := hessian_field hH ht
  let u := fun j => representative (s j)
  have hp (j) (a : Fin d → ℤ) : Function.Periodic (u j) (fun i => (a i : ℝ)) :=
    representative_periodic (hs.periodic_grad j a)
  have hu := hs.congr_ae (ae_eq_refl _) hs.periodic
    (fun j => (hf.field j).agree.symm) hp
  have hv (j) : Continuous (u j) := (hf.field j).continuous
  have hU (j) : TorusW11 (u j) (H j) :=
    (hH j).congr_ae (hf.field j).agree.symm (hp j) (fun _ => ae_eq_refl _) (hH j).periodic_grad
  refine ⟨u,H,hu,hv,hU,hg.of_measure_bound (le_max_left _ _) (volume_le_law_ae hc hl),
    slope_bound_of_mean_zero ?_ hu.integrable_grad (gradient_mean_zero hu)⟩
  obtain ⟨hfin,hn⟩ := hf.moments ht
  exact ⟨fun x => (slopes s x).toReal, fun _ => ENNReal.toReal_nonneg,
    hfin.mono fun _ hx => upperSlope_bound hp hv hx, hn⟩

theorem LogHessianSlice.gradient_bound (hh : LogHessianSlice p M)
    (hM : 0 ≤ M) (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ p x) :
    ∃ s, TorusW11 (fun x => Real.log (p x)) s ∧ (∀ j, Continuous (s j)) ∧
      ∀ j x, |s j x| ≤ momentScoreBound d c M := by
  obtain ⟨s,_,hw,hv,_,_,hb⟩ := hh.representatives hM hc hl
  exact ⟨s,hw,hv,hb⟩

end
end Inviscid
end JabinWang
