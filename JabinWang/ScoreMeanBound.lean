import JabinWang.ScoreDensityRange
import JabinWang.InviscidHessian

/-!
# A bound on a periodic gradient from the first moment of its slope
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

theorem slope_bound_of_mean_zero (hs : SlopeGrowth (torusVolume d) s M)
    (hi : ∀ j, Integrable (s j) (torusVolume d))
    (hz : ∀ j, (∫ x, s j x ∂torusVolume d) = 0) (j : Fin d) (y : Cell d) :
    |s j y| ≤ M := by
  obtain ⟨g,hg,h,hm⟩ := hs
  obtain ⟨hm₁,hm₂⟩ := hm 1 le_rfl
  have he := moment_eq_power hm₁ hg (zero_lt_one : 0 < (1:ℕ))
  have hi' := (hi j).sub (integrable_const (s j y))
  have hg' := hm₁.integrable (by simp)
  calc
    _ = |∫ x, s j x - s j y ∂torusVolume d| := by
      rw [integral_sub (hi j) (integrable_const _),hz]
      simp
    _ ≤ ∫ x, |s j x - s j y| ∂torusVolume d := abs_integral_le_integral_abs
    _ ≤ ∫ x, g x ∂torusVolume d :=
      integral_mono_ae hi'.abs hg' (h.mono fun x hx =>
        (hx y j).trans (mul_le_of_le_one_right (hg x) (torus_radius _)))
    _ ≤ M := by
      simp only [pow_one] at he
      rw [he]
      simpa only [Nat.cast_one,one_mul] using hm₂

theorem gradient_mean_zero (hw : TorusW11 p s) (j) :
    (∫ x, s j x ∂torusVolume d) = 0 := by
  have h := hw.weak j (fun _ => 1) ⟨contDiff_const,fun _ _ => rfl⟩
  simpa [cellPartial] using h

theorem volume_le_law_ae (hc : 0 < c) (hl : ∀ᵐ x ∂torusVolume d, c ≤ p x) :
    torusVolume d ≤ ENNReal.ofReal (max 1 (1/c)) • law p := by
  have he : law (fun x => max c (p x)) = law p := withDensity_congr_ae
    (hl.mono fun _ hx => congrArg ENNReal.ofReal (max_eq_right hx))
  rw [← he]
  exact volume_le_law hc (fun _ => le_max_left _ _)

end
end Inviscid
end JabinWang
