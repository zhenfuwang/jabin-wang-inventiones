import JabinWang.StrongChaos
import JabinWang.Definition2Traces

/-!
# Exchangeability at selected time traces

Invert a permutation in a bounded test and pass to the same cluster
filter in the two pairings. This uses the joint laws and works even
when no limit of the whole flow is known at the final time.
-/

namespace JabinWang
open MeasureTheory Set Filter

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {p : (Fin N → Cell d) → ℝ} {v : ℝ → Cell d → ℝ} {B : ℝ → ℝ} {t s : ℝ}

theorem EssentialCluster.exchangeable (h : EssentialCluster ρ p t s)
    (hm : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (he : ExchangeableOn ρ t) : ExchangeableDensity (torusVolume d) p := by
  obtain ⟨l, hl, hle, hlim⟩ := h
  have he' : ∀ᶠ u in l, ExchangeableDensity (torusVolume d) (ρ u) :=
    he.filter_mono (hle.trans inf_le_right)
  intro e
  refine (density_eq_of_smooth_pairings hm fun φ hφ => ?_).symm
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hp := (measurePreserving_piCongrLeft (fun _ : Fin N => torusVolume d) e).symm
  let ψ := fun x : Fin N → Cell d => φ (x ∘ e.symm)
  have hmψ : Measurable ψ := hφ.1.continuous.measurable.comp
    (measurable_pi_lambda _ fun i => measurable_pi_apply (e.symm i))
  obtain ⟨C, hC⟩ := hφ.2.2
  have hbψ : ∀ x, |ψ x| ≤ C := fun x => hC (x ∘ e.symm)
  have hi (f : (Fin N → Cell d) → ℝ) :
      (∫ x, f (x ∘ e) * φ x ∂m) = ∫ x, f x * ψ x ∂m := by
    refine Eq.trans ?_ (hp.integral_comp' (fun x => f x * ψ x))
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change f (x ∘ e) * φ x = f (x ∘ e) * φ (x ∘ e ∘ e.symm)
    simp [Function.comp_def]
  rw [hi p]
  refine tendsto_nhds_unique_of_eventuallyEq
    (hlim φ hφ.1.continuous.measurable ⟨C, hC⟩) (hlim ψ hmψ ⟨C, hbψ⟩) ?_
  filter_upwards [he'] with u hu
  exact (integral_congr_ae ((hu e).symm.mul (ae_eq_refl φ))).trans (hi (ρ u))

theorem ClosedTraces.exchangeable (h : ClosedTraces ρ q v t B) (he : ExchangeableOn ρ t)
    (hs : s ∈ Icc 0 t) : ExchangeableDensity (torusVolume d) (q s) :=
  (h.essential hs).exchangeable (h.mass s hs) he

end JabinWang
