import JabinWang.WeakPartialLocality
import JabinWang.WeightedReference
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The logarithmic derivative identity before positivity

The weak derivative of the logarithm agrees locally with the
derivative of a logarithm truncated from below. At a zero of a
nonnegative density the totalized Fréchet derivative is zero. These
facts give ∇p = p ∇log p without presupposing any positive minimum.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real Filter Topology FirstOrder

variable {d : ℕ} {p v : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {ε G : ℝ}

theorem CellLipschitz.max_const (h : CellLipschitz p) (ε : ℝ) :
    CellLipschitz (fun x => max (p x) ε) := by
  obtain ⟨hp,C,hC⟩ := h
  refine ⟨fun b x => congrArg (fun a => max a ε) (hp b x), C, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  refine le_trans ?_ (hC.dist_le_mul x y)
  simpa only [NNReal.coe_one, dist_prod_same_right, one_mul] using
    lipschitzWith_max.dist_le_mul (p x,ε) (p y,ε)

theorem CellLipschitz.truncated_score (h : CellLipschitz p)
    (hs : TorusW11 (fun x => log (p x)) s) (j) (hε : 0 < ε) :
    ∀ᵐ x ∂volume, ε < p x → s j x = cellPartial j p x / p x := by
  let q := fun x => max (p x) ε
  have hq : CellLipschitz q := h.max_const ε
  have hl (x) : ε ≤ q x := le_max_right _ _
  obtain ⟨B,hb⟩ := hq.bounded
  obtain ⟨C,hC⟩ := hq.2
  have ha := (hq.w11.cover_partial j).log hC.continuous (hq.w11.local_grad j)
    hε hl (fun x => (Real.le_norm_self _).trans (hb x))
  have hi : LocallyIntegrable (fun x => cellPartial j q x / q x) volume := by
    have hm : Measurable (cellPartial j q) := measurable_fderiv_apply_const ℝ q (Pi.single j 1)
    exact (locallyIntegrable_const (C / ε : ℝ)).mono
      (hm.div hC.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x =>
        (quotient_bound hε (hl x) (lipschitz_partial_bound hC j x)).trans (le_abs_self _))
  have hh := (hs.cover_partial j).local_ae ha hs.locally_integrable
    (hC.continuous.log (fun x => (hε.trans_le (hl x)).ne')).locallyIntegrable (hs.local_grad j) hi
  filter_upwards [hh] with x hx
  intro hu
  have ht : q =ᶠ[𝓝 x] p := by
    filter_upwards [(Classical.choose_spec h.2).continuous.continuousAt.eventually
      (lt_mem_nhds hu)] with y hy
    exact max_eq_left hy.le
  rw [hx (ht.symm.fun_comp log), ht.self_of_nhds, cellPartial, ht.fderiv_eq, cellPartial]

theorem CellLipschitz.score_product_ae (h : CellLipschitz p) (h0 : ∀ x, 0 ≤ p x)
    (hs : TorusW11 (fun x => log (p x)) s) (j) :
    cellPartial j p =ᵐ[volume] fun x => p x * s j x := by
  have hv (n : ℕ) := h.truncated_score hs j (by positivity : 0 < 1 / ((n : ℝ)+1))
  filter_upwards [ae_all_iff.mpr hv] with x hx
  rcases (h0 x).eq_or_lt with hu | hu
  · have hm : IsLocalMin p x := Eventually.of_forall fun y => hu.ge.trans (h0 y)
    rw [cellPartial, hm.fderiv_eq_zero, ← hu, zero_mul, ContinuousLinearMap.zero_apply]
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hu)).exists
  rw [hx n hn, mul_div_cancel₀ _ hu.ne']

theorem LogGradientSlice.weighted (hg : LogGradientSlice v G) (h : CellLipschitz p)
    (he : p =ᵐ[volume] v) (h0 : ∀ x, 0 ≤ p x)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic v (fun i => (b i : ℝ))) :
    WeightedScoreSlice v G := by
  obtain ⟨s,hs,hm⟩ := hg
  have hs' := hs.congr_ae (he.symm.fun_comp log) (fun b x => congrArg log (h.1 b x))
    (fun _ => ae_eq_refl _) hs.periodic_grad
  refine ⟨s, h.w11.congr_ae he hp ?_ ?_, hm⟩
  · exact fun j => (h.score_product_ae h0 hs' j).trans (he.mul (ae_eq_refl _))
  exact fun j b x => congrArg₂ (· * ·) (hp b x) (hs.periodic_grad j b x)

end JabinWang.Inviscid
