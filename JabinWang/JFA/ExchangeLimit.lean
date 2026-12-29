import JabinWang.JFA.CompactPath
import JabinWang.CyclicMarginal
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Exchangeability under weak convergence of densities

Testing a permuted density amounts to permuting the bounded test
in the opposite direction. This works on infinite phase volume.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped ENNReal

variable {Z I : Type*} [MeasurableSpace Z] {m : Measure Z} [SigmaFinite m]
    {N : ℕ} {l : Filter I} [l.NeBot] {p : I → (Fin N → Z) → ℝ}
    {q : (Fin N → Z) → ℝ}

theorem exchangeable_limit (hq : Integrable q (iid m N))
    (hw : Weak (iid m N) l p q) (he : ∀ᶠ i in l, ExchangeableDensity m (p i)) :
    ExchangeableDensity m q := by
  intro e
  have hm := (measurePreserving_piCongrLeft (fun _ : Fin N => m) e).symm
  have hi : Integrable (fun x => q (x ∘ e)) (iid m N) :=
    hm.integrable_comp_of_integrable hq
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi hq
  intro s hs _
  let φ := s.indicator (fun _ => (1 : ℝ))
  let ψ := fun x : Fin N → Z => φ (x ∘ e.symm)
  have hφ : MemLp φ ∞ (iid m N) := (memLp_top_const _).indicator hs
  have hψ : MemLp ψ ∞ (iid m N) := hφ.comp_measurePreserving
    (measurePreserving_piCongrLeft (fun _ : Fin N => m) e.symm).symm
  have hset (g : (Fin N → Z) → ℝ) :
      (∫ x in s, g x ∂iid m N) = ∫ x, g x * φ x ∂iid m N := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ s <;> simp [φ,hx])
  have hperm (g : (Fin N → Z) → ℝ) :
      (∫ x, g (x ∘ e) * φ x ∂iid m N) = ∫ x, g x * ψ x ∂iid m N := by
    refine Eq.trans ?_ (hm.integral_comp' (fun x => g x * ψ x))
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change g (x ∘ e) * φ x = g (x ∘ e) * φ (x ∘ e ∘ e.symm)
    simp [Function.comp_def]
  rw [hset,hset,hperm]
  refine tendsto_nhds_unique_of_eventuallyEq (hw ψ hψ) (hw φ hφ) ?_
  filter_upwards [he] with i hi
  exact (hperm _).symm.trans (integral_congr_ae ((hi e).mul (ae_eq_refl _)))


end
end JabinWang.JFA.Split
