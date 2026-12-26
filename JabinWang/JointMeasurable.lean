import JabinWang.ProductDensity
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# A jointly measurable version of a family of densities

Setwise continuity makes the family of laws a measurable kernel. The
kernel Radon–Nikodym derivative supplies a single jointly measurable
density while preserving the law at every time on the closed interval.
-/

namespace JabinWang
open MeasureTheory ProbabilityTheory Set

/-- Equality holds almost everywhere in space at each individual time.
The exceptional spatial set may depend on the time. -/
theorem exists_jointly_measurable_density {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] {m : Measure Ω} [IsProbabilityMeasure m]
    {t : ℝ} {p : ℝ → Ω → ℝ}
    (hm : ∀ s ∈ Icc 0 t, Measurable (p s))
    (hp : ∀ s ∈ Icc 0 t, ∀ x, 0 ≤ p s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, p s x ∂m) = 1)
    (hcont : ∀ S : Set Ω, MeasurableSet S → ContinuousOn (fun s => ∫ x in S, p s x ∂m)
      (Icc 0 t)) :
    ∃ q : ℝ → Ω → ℝ, Measurable (Function.uncurry q) ∧ (∀ s x, 0 ≤ q s x) ∧
      ∀ s ∈ Icc 0 t, q s =ᵐ[m] p s := by
  classical
  let M (s : ℝ) := m.withDensity (fun x => ENNReal.ofReal (p s x))
  let L := (Icc 0 t).piecewise M (fun _ => m)
  have hL : Measurable L := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have hc : ContinuousOn (fun s => M s S) (Icc 0 t) := by
      refine (ENNReal.continuous_ofReal.comp_continuousOn (hcont S hS)).congr ?_
      intro s hs
      have hi : Integrable (p s) (m.restrict S) :=
        (integrable_of_integral_eq_one (hmass s hs)).restrict
      exact (withDensity_apply _ hS).trans
        (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hp s hs))).symm
    have heq : (fun s => L s S) = (Icc 0 t).piecewise (fun s => M s S) (fun _ => m S) := by
      funext s
      by_cases hs : s ∈ Icc 0 t <;> simp [L, hs]
    rw [heq]
    exact hc.measurable_piecewise continuousOn_const measurableSet_Icc
  let κ : Kernel ℝ Ω := ⟨L, hL⟩
  haveI : IsMarkovKernel κ := by
    constructor
    intro s
    change IsProbabilityMeasure (L s)
    by_cases hs : s ∈ Icc 0 t
    · rw [show L s = M s by simp [L, hs]]
      exact isProbabilityMeasure_withDensity_of_mass (hp s hs) (hmass s hs)
    · simp [L, hs]
      infer_instance
  let η := Kernel.const ℝ m
  refine ⟨fun s x => (κ.rnDeriv η s x).toReal, (κ.measurable_rnDeriv η).ennreal_toReal,
    fun _ _ => ENNReal.toReal_nonneg, ?_⟩
  intro s hs
  have hκ : κ s = M s := by change L s = M s; simp [L, hs]
  have h : κ.rnDeriv η s =ᵐ[m] (κ s).rnDeriv m := Kernel.rnDeriv_eq_rnDeriv_measure
  rw [hκ] at h
  filter_upwards [h.trans (m.rnDeriv_withDensity (hm s hs).ennreal_ofReal)] with x hx
  exact (congrArg ENNReal.toReal hx).trans (ENNReal.toReal_ofReal (hp s hs x))

end JabinWang
