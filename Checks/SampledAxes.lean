import Checks.SampledRates
import JabinWang.Theorem3Completed

/-!
# The two estimates allow arbitrary changes on one row and one column
-/

namespace JabinWang

open MeasureTheory Set Filter Function SampledRows
open scoped ENNReal Topology

namespace Checks.Sampled

open Empirical Spikes

/-- The exceptional values need not form measurable functions. -/
noncomputable def axes (a : ℝ) (g h : ℝ → ℝ) (x z : ℝ) :=
  if x = 0 then g z else if z = 0 then h x else Empirical.diagonal a x z

theorem axes_agree (a : ℝ) (g h : ℝ → ℝ) :
    Agreement uniform (Empirical.diagonal a) (axes a g h) := by
  have he : ∀ᵐ x ∂uniform, x ≠ 0 := by simp [ae_iff]
  constructor
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with p hx hz
    simp only [uncurry, axes, if_neg hx, if_neg hz]
  · filter_upwards [he] with x hx
    simp only [axes, if_neg hx]

/-- Arbitrary prescriptions at zero. All particle counts retain the two
bounds despite the absence of pointwise hypotheses on the axes. -/
theorem both {a : ℝ} (ha : 0 ≤ a) (h₃ : a < 1 / (2 * Real.exp 1))
    (h₄ : theorem4Gamma a < 1) (g h : ℝ → ℝ) {N : ℕ} (i : Fin N) :
    let φ := axes a g h
    (∫ x : Fin N → ℝ, Real.exp ((1 / (N : ℝ)) *
      ∑ j, ∑ k, φ (x i) (x j) * φ (x i) (x k)) ∂(Measure.pi fun _ => uniform)) ≤
        theorem3Constant a ∧
    partitionFunction uniform φ N ≤ 2 / (1 - theorem4Gamma a) := by
  have he := axes_agree a g h
  have hm := diagonal_measurable a
  have hp : AEMeasurable (uncurry (axes a g h)) (uniform.prod uniform) :=
    hm.aemeasurable.congr he.pair
  have hd : AEMeasurable (fun x => axes a g h x x) uniform :=
    (hm.comp (measurable_id.prodMk measurable_id)).aemeasurable.congr he.self
  have hc := (centered_of_all (diagonal_centered uniform a)).congr he
  have hb : ∀ᵐ p ∂uniform.prod uniform, |axes a g h p.1 p.2| ≤ a := by
    filter_upwards [he.pair] with p h'
    rw [← show Empirical.diagonal a p.1 p.2 = axes a g h p.1 p.2 from h']
    unfold Empirical.diagonal
    split <;> simp [abs_of_nonneg ha, ha]
  have hs : ∀ᵐ x ∂uniform, |axes a g h x x| ≤ a := by
    filter_upwards [he.self] with x hx
    rw [← hx]
    simp [Empirical.diagonal, abs_of_nonneg ha]
  have hg : gamma uniform (axes a g h) = BorelRows.gamma uniform (kernel a atom) := by
    rw [gamma, ← he.rate_eq, diagonal_rate, BorelRows.gamma, exact_rate]
  have hγ := hg.trans_lt (small_gamma ha h₄)
  refine ⟨(theorem3_completed hp hd ha hb hs hc.row h₃ i).2, ?_⟩
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have H := theorem4_empirical_ae hp hd hc hγ hN
  rwa [hg, BorelRows.gamma_real, exact_rate, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg ha, ENNReal.toReal_ofReal ha] at H

theorem both_exceptions (a : ℝ) :
    let φ := axes a (fun _ => 1) (fun _ => 1)
    (∫ x, φ x 0 ∂uniform) = 1 ∧ (∫ z, φ 0 z ∂uniform) = 1 ∧ Centered uniform φ := by
  refine ⟨?_, ?_, (centered_of_all (diagonal_centered uniform a)).congr (axes_agree _ _ _)⟩
  · simp [axes]
  · simp [axes]

end Checks.Sampled

end JabinWang
