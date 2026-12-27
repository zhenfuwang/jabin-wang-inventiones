import JabinWang.GradientSlab

/-!
# Marginal gradients and exchangeability

The projected weak derivative has finite Fisher information and vanishes
on the marginal vacuum. Equality of marginal densities at almost every
time implies equality of their weak derivatives, independently of the
specific representative at time zero.
-/

namespace JabinWang
open MeasureTheory Set

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {w u : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {t : ℝ}

theorem GradientSlab.congr_density (h : GradientSlab ρ w e t) (hp : ProbabilityData q t)
    (ha : ∀ᵐ s ∂volume.restrict (Icc 0 t), ρ s =ᵐ[Measure.pi fun _ => torusVolume d] q s) :
    GradientSlab q w e t := by
  have he : Function.uncurry ρ =ᵐ[configurationMeasure (torusVolume d) N t] Function.uncurry q :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h.probability.measurable hp.measurable)).mpr
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ha)
  exact ⟨hp, h.fisher.congr_density he, (h.slices.and ha).mono fun _ hs => hs.1.congr_density hs.2⟩

theorem GradientSlab.unique (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (h' : GradientSlab ρ u e t) (i : Fin N) :
    w i =ᵐ[configurationMeasure (torusVolume d) N t] u i := by
  obtain ⟨q, hq, hp, hn⟩ := h.probability.version
  exact DistributionGradient.unique e hq.measurable' hp (fun s _ => hn s)
    (h.distribution.congr hq) (h'.distribution.congr hq)
    (h.fisher.congr_density (hq.on_prefix le_rfl))
    (h'.fisher.congr_density (hq.on_prefix le_rfl)) i

variable [CompleteSpace E]

theorem GradientSlab.projection_fisher (h : GradientSlab ρ w e t) (a : Fin k ↪ Fin N) (i : Fin k) :
    let m := torusVolume d
    let J := fun z : ℝ × (Fin k → Cell d) =>
      ‖marginalGradient m a w i z‖ ^ 2 / marginalFlow m a ρ z.1 z.2
    Integrable J (configurationMeasure m k t) ∧
    (∫ z, J z ∂configurationMeasure m k t) ≤
      ∫ z, ‖w (a i) z‖ ^ 2 / ρ z.1 z.2 ∂configurationMeasure m N t := by
  intro m J
  have hi : Integrable (fun z => fisherCost (ρ z.1 z.2) (w (a i) z) 0)
      (configurationMeasure m N t) := by
    simp only [fisherCost_zero]
    exact h.fisher.fisher (a i)
  have he := (h.data (a i)).cost_projection (a := a) (b := fun _ => 0) aestronglyMeasurable_const hi
  simp only [fisherCost_zero] at he
  exact he

theorem GradientSlab.project (h : GradientSlab ρ w e t) (a : Fin k ↪ Fin N) :
    GradientSlab (marginalFlow (torusVolume d) a ρ) (marginalGradient (torusVolume d) a w) e t := by
  refine ⟨h.probability.marginal a, ⟨fun i => ?_, fun i => ?_, fun i =>
    (h.projection_fisher a i).1⟩, ?_⟩
  · exact ((h.data (a i)).project a).gradient.aestronglyMeasurable
  · exact ((h.data (a i)).project a).vacuum
  · have he (i : Fin N) := (h.data i).gradient.prod_right_ae
    have ha := ae_all_iff.mpr he
    rw [restrict_Ioc_eq_restrict_Icc] at ha
    filter_upwards [ha, h.slices, h.probability.probability] with s hs hg hp
    exact hg.project (integrable_of_integral_eq_one hp.2) hs a

/-- A relabeling of the observed coordinates does not change the derivative. -/
theorem GradientSlab.marginal_permute (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t)
    (a : Fin k ↪ Fin N) (π : Equiv.Perm (Fin N)) (i : Fin k) :
    marginalGradient (torusVolume d) (a.trans π.toEmbedding) w i
      =ᵐ[configurationMeasure (torusVolume d) k t] marginalGradient (torusVolume d) a w i := by
  have he := (hex.and h.probability.probability).mono fun _ hs => hs.1.marginal_permute hs.2.2 a π
  have hb := h.project a
  exact ((h.project (a.trans π.toEmbedding)).congr_density hb.probability he).unique e hb i

end JabinWang
