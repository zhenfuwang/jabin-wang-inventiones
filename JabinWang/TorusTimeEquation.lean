import JabinWang.PeriodizedTest
import JabinWang.ReferenceTimeEquation

/-!
# The reference time equation on the torus

Periodization transfers a compactly supported test on the spatial cover
to a single periodic test. The same test pairs with the initial density,
the evolving density and the source, even though the latter two have
integrable periodic slices only at almost every time.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ}

/-- The weak time equation tested on one half-open cell. The initial
trace is included by subtracting its spatial pairing. -/
def TorusTimeEquation (r g : ℝ → Cell d → ℝ) (t : ℝ) : Prop :=
  ∀ ψ : Cell d → ℝ, PeriodicTest ψ →
    ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η t = 0 →
      (∫ s in (0 : ℝ)..t, ((∫ x, r s x * ψ x ∂torusVolume d) -
        (∫ x, r 0 x * ψ x ∂torusVolume d)) * deriv η s) =
        -(∫ s in (0 : ℝ)..t, (∫ x, g s x * ψ x ∂torusVolume d) * η s)

variable {r g g' : ℝ → Cell d → ℝ} {t : ℝ}

/-- Changing the source on a null set of times leaves the equation unchanged. -/
theorem TorusTimeEquation.congr_source (h : TorusTimeEquation r g t) (ht : 0 ≤ t)
    (he : ∀ᵐ q ∂volume.restrict (Icc 0 t), g q = g' q) : TorusTimeEquation r g' t := by
  intro ψ hψ η hη hend
  rw [h ψ hψ η hη hend]
  apply congrArg Neg.neg
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
  filter_upwards [he] with q hq
  rw [hq]

/-- A periodic weak time equation induces the distributional time
equation on the whole spatial cover. -/
theorem TorusTimeEquation.toCover (h : TorusTimeEquation r g t) (ht : 0 ≤ t)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic (r 0) (fun j => (b j : ℝ)))
    (hi : Integrable (r 0) (torusVolume d))
    (hr : ∀ᵐ q ∂volume.restrict (Icc 0 t),
      (∀ b : Fin d → ℤ, Function.Periodic (r q) (fun j => (b j : ℝ))) ∧
        Integrable (r q) (torusVolume d))
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t),
      (∀ b : Fin d → ℤ, Function.Periodic (g q) (fun j => (b j : ℝ))) ∧
        Integrable (g q) (torusVolume d)) :
    ReferenceTimeEquation r g t := by
  intro ψ hψ hs η hη hend
  obtain ⟨φ, hφ, hpair⟩ := exists_periodized_test hψ hs
  refine Eq.trans ?_ ((h φ hφ η hη hend).trans ?_)
  · refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hr] with q hq
    rw [hpair (r q) hq.1 hq.2, hpair (r 0) hp hi]
  · apply congrArg Neg.neg
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hg] with q hq
    rw [hpair (g q) hq.1 hq.2]

/-- For periodic slices, the distributional time equation on the cover
can also be tested on the torus. A normalized bump supplies the compact lift. -/
theorem TorusTimeEquation.ofCover (h : ReferenceTimeEquation r g t) (ht : 0 ≤ t)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic (r 0) (fun j => (b j : ℝ)))
    (hi : Integrable (r 0) (torusVolume d))
    (hr : ∀ᵐ q ∂volume.restrict (Icc 0 t),
      (∀ b : Fin d → ℤ, Function.Periodic (r q) (fun j => (b j : ℝ))) ∧
        Integrable (r q) (torusVolume d))
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t),
      (∀ b : Fin d → ℤ, Function.Periodic (g q) (fun j => (b j : ℝ))) ∧
        Integrable (g q) (torusVolume d)) :
    TorusTimeEquation r g t := by
  intro φ hφ η hη hend
  obtain ⟨ψ, hψ, hs, he⟩ := hφ.exists_compact_lift
  have hpair := periodized_pairing hψ hs
  rw [he] at hpair
  refine Eq.trans ?_ ((h ψ hψ hs η hη hend).trans ?_)
  · refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hr] with q hq
    rw [hpair (r q) hq.1 hq.2, hpair (r 0) hp hi]
  · apply congrArg Neg.neg
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hg] with q hq
    rw [hpair (g q) hq.1 hq.2]

end JabinWang
