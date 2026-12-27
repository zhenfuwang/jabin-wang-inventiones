import JabinWang.LawProjection
import JabinWang.StrongChaos

/-!
# Relabeling the observed pair

The regularized integral depends only on the marginal law. Almost
everywhere exchangeability suffices to move the first observed particle
to any label without changing that law.
-/

namespace JabinWang
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N k d : ℕ} {p : (Fin N → X) → ℝ}

theorem ExchangeableDensity.marginal_permute (h : ExchangeableDensity μ p)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1) (a : Fin k ↪ Fin N)
    (e : Equiv.Perm (Fin N)) :
    marginalDensity μ (a.trans e.toEmbedding) p =ᵐ[Measure.pi fun _ => μ]
      marginalDensity μ a p := by
  let a' := a.trans e.toEmbedding
  have he (g : (Fin k → X) → ℝ) (hg : BoundedObservable g) :
      (∫ y, marginalDensity μ a' p y * g y ∂Measure.pi fun _ => μ) =
        ∫ y, marginalDensity μ a p y * g y ∂Measure.pi fun _ => μ := by
    rw [marginalDensity_test a' hm hg, marginalDensity_test a hm hg]
    have hp := (measurePreserving_piCongrLeft (fun _ : Fin N => μ) e).symm
    refine Eq.trans ?_ (hp.integral_comp' (fun x => p x * g (x ∘ a)))
    exact integral_congr_ae ((h e).symm.mul (ae_eq_refl _))
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (integrable_of_integral_eq_one (marginalDensity_mass a' hm))
    (integrable_of_integral_eq_one (marginalDensity_mass a hm)) ?_
  intro S hS _
  let g := S.indicator (fun _ => (1 : ℝ))
  have hg : BoundedObservable g :=
    ⟨measurable_const.indicator hS, 1, fun y => by by_cases hy : y ∈ S <;> simp [g, hy]⟩
  have hid (f : (Fin k → X) → ℝ) : (fun y => f y * g y) = S.indicator f := by
    ext y
    by_cases hy : y ∈ S <;> simp [g, hy]
  simpa only [hid, integral_indicator hS] using he g hg

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {t s : ℝ}

theorem ParticleVersion.marginal (h : ParticleVersion ρ q t) (a : Fin k ↪ Fin N) :
    ParticleVersion (marginalFlow (torusVolume d) a ρ) (marginalFlow (torusVolume d) a q) t :=
  ⟨measurable_marginalFlow _ a h.measurable, measurable_marginalFlow _ a h.measurable',
    marginalDensity_congr a h.initial, h.agree.mono fun _ hu => marginalDensity_congr a hu⟩

noncomputable def marginalLaw (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (s : ℝ) (a : Fin k ↪ Fin N) : Measure (ℝ × (Fin k → Cell d)) :=
  particleLaw (Measure.pi fun _ => torusVolume d) (marginalFlow (torusVolume d) a ρ) s

theorem ExchangeableOn.marginalLaw_permute (h : ExchangeableOn ρ t)
    (hp : ProbabilityData ρ t) (hs : s ≤ t) (a : Fin k ↪ Fin N) (e : Equiv.Perm (Fin N)) :
    marginalLaw ρ s (a.trans e.toEmbedding) = marginalLaw ρ s a := by
  apply withDensity_congr_ae
  have ha : ∀ᵐ u ∂volume.restrict (Icc 0 t),
      marginalFlow (torusVolume d) (a.trans e.toEmbedding) ρ u =ᵐ[Measure.pi fun _ => torusVolume d]
        marginalFlow (torusVolume d) a ρ u :=
    (h.and hp.probability).mono fun u hu => hu.1.marginal_permute hu.2.2 a e
  have hb := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_marginalFlow (torusVolume d) (a.trans e.toEmbedding) hp.measurable)
    (measurable_marginalFlow (torusVolume d) a hp.measurable))
    (μ := volume.restrict (Ioc 0 s)) (ν := Measure.pi fun _ => torusVolume d)).mpr
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right hs)) ha)
  exact hb.mono fun _ hz => congrArg ENNReal.ofReal hz

end JabinWang
