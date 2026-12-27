import JabinWang.CoordinateInformation

/-!
# Superadditivity of the relative Fisher information

Each observed coordinate costs at most its contribution in the joint
law. Under exchangeability it costs at most the mean contribution of
all N coordinates. The factor one is independent of the marginal order.
-/

namespace JabinWang
open MeasureTheory Set

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {r : ℝ → Cell d → ℝ} {t c M : ℝ}

noncomputable def marginalInformation (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (r : ℝ → Cell d → ℝ)
    (t : ℝ) (a : Fin k ↪ Fin N) (i : Fin k) : ℝ :=
  coordinateInformation (marginalFlow (torusVolume d) a ρ)
    (marginalGradient (torusVolume d) a w) e r t i

namespace GradientSlab

variable [CompleteSpace E]

theorem information_permute (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (r : ℝ → Cell d → ℝ)
    (a : Fin k ↪ Fin N) (π : Equiv.Perm (Fin N)) (i : Fin k) :
    marginalInformation ρ w e r t (a.trans π.toEmbedding) i =
      marginalInformation ρ w e r t a i := by
  refine coordinateInformation_congr ?_ (h.marginal_permute e hex a π i) e r
  have hm := h.probability.measurable
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_marginalFlow _ (a.trans π.toEmbedding) hm) (measurable_marginalFlow _ a hm))).mpr ?_
  rw [restrict_Ioc_eq_restrict_Icc]
  filter_upwards [hex, h.probability.probability] with s hs hp
  exact hs.marginal_permute hp.2 a π

theorem information_project_of_score {e : Fin d → E} (h : GradientSlab ρ w e t) (he : Orthonormal ℝ e)
    (hc : 0 < c) (hs : ScoreSlab r t c M) (a : Fin k ↪ Fin N) (i : Fin k) :
    marginalInformation ρ w e r t a i ≤ coordinateInformation ρ w e r t (a i) := by
  have hb := (canonicalScore_stronglyMeasurable e hs.measurable i).aestronglyMeasurable
    (μ := configurationMeasure (torusVolume d) k t)
  exact ((h.data (a i)).cost_projection (a := a) hb (h.cost_integrable_of_score he hc hs (a i))).2

theorem information_project {e : Fin d → E} (h : GradientSlab ρ w e t) (he : Orthonormal ℝ e)
    (hc : 0 < c) (hs : SobolevSlab r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (hM : 0 ≤ M) (a : Fin k ↪ Fin N) (i : Fin k) :
    marginalInformation ρ w e r t a i ≤ coordinateInformation ρ w e r t (a i) :=
  information_project_of_score h he hc (hs.score hM) a i

theorem marginalInformation_le_of_score (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (hc : 0 < c)
    (hs : ScoreSlab r t c M) (a : Fin k ↪ Fin N) (i : Fin k) :
    marginalInformation ρ w e r t a i ≤ fisherIntegral ρ w e r t := by
  have hn : 0 < N := (a i).pos
  rw [fisherIntegral_coordinates h.probability, le_div_iff₀' (Nat.cast_pos.mpr hn)]
  have hu (j : Fin N) (_ : j ∈ Finset.univ) :
      marginalInformation ρ w e r t a i ≤ coordinateInformation ρ w e r t j := by
    let π := Equiv.swap (a i) j
    rw [← h.information_permute e hex r a π i]
    have hj : (a.trans π.toEmbedding) i = j := Equiv.swap_apply_left _ _
    exact (h.information_project_of_score e.orthonormal hc hs (a.trans π.toEmbedding) i).trans_eq
      (congrArg _ hj)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using Finset.sum_le_sum hu

theorem marginalInformation_le (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (hc : 0 < c)
    (hs : SobolevSlab r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (hM : 0 ≤ M) (a : Fin k ↪ Fin N) (i : Fin k) :
    marginalInformation ρ w e r t a i ≤ fisherIntegral ρ w e r t :=
  marginalInformation_le_of_score e h hex hc (hs.score hM) a i

/-- The Fisher analogue of (12), in the per-particle normalization. -/
theorem marginalFisher_le_of_score (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (hc : 0 < c)
    (hs : ScoreSlab r t c M) (hk : 0 < k) (a : Fin k ↪ Fin N) :
    fisherIntegral (marginalFlow (torusVolume d) a ρ) (marginalGradient (torusVolume d) a w)
      e r t ≤ fisherIntegral ρ w e r t := by
  rw [fisherIntegral_coordinates (h.probability.marginal a), div_le_iff₀' (Nat.cast_pos.mpr hk)]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    h.marginalInformation_le_of_score e hex hc hs a i
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    marginalInformation] using hu

theorem marginalFisher_le (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (hc : 0 < c)
    (hs : SobolevSlab r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (hM : 0 ≤ M) (hk : 0 < k) (a : Fin k ↪ Fin N) :
    fisherIntegral (marginalFlow (torusVolume d) a ρ) (marginalGradient (torusVolume d) a w)
      e r t ≤ fisherIntegral ρ w e r t :=
  marginalFisher_le_of_score e h hex hc (hs.score hM) hk a

end GradientSlab
end JabinWang
