import JabinWang.TorusWeakHessian
import JabinWang.TiltedEnvelope

/-!
# The weak Hessian of a density from its logarithmic Hessian
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

theorem LpGrowth.of_domination_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a h : X → ℝ} (ha : LpGrowth μ a L) (hm : AEMeasurable h μ)
    (he : ∀ᵐ x ∂μ, |h x| ≤ a x) : LpGrowth μ h L := by
  refine (ha.of_domination hm.measurable_mk ?_).congr_ae hm.ae_eq_mk.symm
  filter_upwards [he,hm.ae_eq_mk] with x hx hy
  rwa [Real.norm_eq_abs,← hy]

namespace Inviscid

/-- The factor multiplying the score product is the density itself. -/
noncomputable def densityRow (u : Cell d → ℝ) (s : Fin d → Cell d → ℝ)
    (H : Fin d → Fin d → Cell d → ℝ) (j i : Fin d) (x : Cell d) :=
  H j i x * u x + s j x * (u x * s i x)

theorem score_product_hessian (hu : TorusW11 u (fun j x => u x * s j x))
    (hs : ∀ j, TorusW11 (s j) (H j)) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : ∀ᵐ x ∂volume, |u x| ≤ B) (hl : ∀ j x, |s j x| ≤ L) :
    TorusWeakHessian u (fun j x => u x * s j x) (densityRow u s H) := by
  refine ⟨hu,fun j => ?_⟩
  have h (i) : ∀ᵐ x ∂volume, |u x * s i x| ≤ B * L :=
    hb.mono fun x hx => (abs_mul _ _).le.trans
      (mul_le_mul hx (hl i x) (abs_nonneg _) hB)
  have hw := (hs j).mul_weak hu hB (mul_nonneg hB hL) hb h
  rw [show (fun x => u x * s j x) = (fun x => s j x * u x) from funext fun _ => mul_comm _ _]
  exact hw

theorem densityRow_bound {x : Cell d} (hb : |u x| ≤ B)
    (hl : ∀ j, |s j x| ≤ L) (H : Fin d → Fin d → Cell d → ℝ) (j i : Fin d) :
    |densityRow u s H j i x| ≤ B * (hessSize H x + L ^ 2) := by
  have hB := (abs_nonneg _).trans hb
  have hL := (abs_nonneg _).trans (hl j)
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  exact (add_le_add (mul_le_mul (entry_le_hessSize H j i x) hb (abs_nonneg _)
    ((abs_nonneg _).trans (entry_le_hessSize H j i x)))
    (mul_le_mul (hl j) (mul_le_mul hb (hl i) (abs_nonneg _) hB)
      (by positivity) hL)).trans_eq (by ring)

noncomputable def densityRowRate (d : ℕ) (c B M : ℝ) :=
  B * (max 1 (1/c) * M + momentScoreBound d c M ^ 2)

theorem densityRowRate_nonneg (d : ℕ) (c : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    0 ≤ densityRowRate d c B M := by
  have h : 0 ≤ max 1 (1/c) := zero_le_one.trans (le_max_left _ _)
  unfold densityRowRate
  positivity

theorem LogHessianSlice.density_hessian (hh : LogHessianSlice u M) (hM : 0 ≤ M)
    (hc : 0 < c) (hB : 0 ≤ B) (hp : ∀ a : Fin d → ℤ,
      Function.Periodic u (fun i => (a i : ℝ))) (hr : ∀ᵐ x ∂volume, u x ∈ Icc c B) :
    ∃ g A, TorusWeakHessian u g A ∧
      ∀ j i, LpGrowth (torusVolume d) (A j i) (densityRowRate d c B M) := by
  obtain ⟨s,H,hs,_,hH,hg,hb⟩ := hh.representatives hM hc
    (ae_restrict_of_ae (hr.mono fun _ hx => hx.1))
  have hL := momentScoreBound_nonneg d c hM
  have h₀ : ∀ᵐ x ∂volume, 0 < u x := hr.mono fun _ hx => hc.trans_le hx.1
  have h₁ : ∀ᵐ x ∂volume, |u x| ≤ B :=
    hr.mono fun _ hx => (abs_of_pos (hc.trans_le hx.1)).le.trans hx.2
  have hw := score_product_hessian (recover_score_product hs hL hb hp h₀) hH hB hL h₁ hb
  refine ⟨_,_,hw,fun j i =>
    ((hg.add_const (sq_nonneg (momentScoreBound d c M))).const_mul hB).of_domination_ae
      ((hw.rows j).integrable_grad i).aemeasurable ?_⟩
  exact ae_restrict_of_ae (h₁.mono fun x hx => densityRow_bound hx (fun k => hb k x) H j i)

end Inviscid
end JabinWang
