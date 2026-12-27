import JabinWang.GradientError

/-!
# The integrated W¹,¹ error of observed marginals

Use the sum of the density norm and the Euclidean norms of the k
vector derivatives. In addition, track the largest single derivative
error for orders k that grow with N.
-/

namespace JabinWang
open MeasureTheory Real Set
open scoped ENNReal

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {r v : ℝ → Cell d → ℝ} {t c M B I : ℝ}

noncomputable def marginalDerivativeError (k : ℕ) (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (r : ℝ → Cell d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ a : Fin k ↪ Fin N, ⨆ i, eLpNorm
    (marginalGradient (torusVolume d) a w i - tensorGradient k e r i)
    1 (configurationMeasure (torusVolume d) k t)

noncomputable def marginalSobolevError (k : ℕ) (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (r : ℝ → Cell d → ℝ) (t : ℝ) :
    ℝ≥0∞ :=
  let m := torusVolume d
  let ν := configurationMeasure m k t
  ⨆ a : Fin k ↪ Fin N,
    eLpNorm (Function.uncurry (marginalFlow m a ρ) - Function.uncurry (tensorFlow k r)) 1 ν +
      ∑ i, eLpNorm (marginalGradient m a w i - tensorGradient k e r i) 1 ν

theorem marginalSobolevError_le (hp : ProbabilityData ρ t) (ht : 0 ≤ t)
    (hq : ProbabilityData (tensorFlow k r) t) (hB : 0 ≤ B)
    (hu : essentialMarginalError k ρ r t ≤ ENNReal.ofReal B) :
    marginalSobolevError k ρ w e r t ≤
      ENNReal.ofReal (t * B) + k * marginalDerivativeError k w e r t := by
  apply iSup_le
  intro a
  apply add_le_add
  · have hi := (hp.marginal a).integrable.sub hq.integrable
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi]
    exact ENNReal.ofReal_le_ofReal ((hp.marginal a).l1_integral_le hq ht hB (marginal_l1_ae a hu))
  · have h (i : Fin k) (_ : i ∈ Finset.univ) :
        eLpNorm (marginalGradient (torusVolume d) a w i - tensorGradient k e r i)
          1 (configurationMeasure (torusVolume d) k t) ≤ marginalDerivativeError k w e r t :=
      le_iSup₂_of_le a i le_rfl
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum h

theorem GradientSlab.marginalDerivativeError_le_of_score (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (hc : 0 < c) (ht : 0 ≤ t)
    (hs : ScoreSlab r t c M) (hv : ReferenceVersion r v t c) (hB : 0 ≤ B)
    (hu : essentialMarginalError k ρ r t ≤ ENNReal.ofReal B) (hi : fisherIntegral ρ w e r t ≤ I) :
    marginalDerivativeError k w e r t ≤
      ENNReal.ofReal (√t * √I + t * B * (d * (M / c))) := by
  haveI := FiniteDimensional.of_fintype_basis e.toBasis
  haveI := FiniteDimensional.complete ℝ E
  refine iSup₂_le fun a i => ?_
  have ha := h.project a
  have hq := hs.tensor e.orthonormal hc ht hv k
  have hi' := (h.marginalInformation_le_of_score e hex hc hs a i).trans hi
  have he := ha.derivativeError_le_of_score e.orthonormal hc ht hs hv hB (marginal_l1_ae a hu) i
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
    ((ha.data i).gradient.sub (hq.data i).gradient)]
  exact ENNReal.ofReal_le_ofReal (he.trans
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi') (Real.sqrt_nonneg _)) le_rfl))

theorem GradientSlab.marginalDerivativeError_le (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (hc : 0 < c) (ht : 0 ≤ t)
    (hs : SobolevSlab r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (hM : 0 ≤ M) (hv : ReferenceVersion r v t c) (hB : 0 ≤ B)
    (hu : essentialMarginalError k ρ r t ≤ ENNReal.ofReal B) (hi : fisherIntegral ρ w e r t ≤ I) :
    marginalDerivativeError k w e r t ≤
      ENNReal.ofReal (√t * √I + t * B * (d * (FirstOrder.size r t / c))) :=
  GradientSlab.marginalDerivativeError_le_of_score e h hex hc ht (hs.score hM) hv hB hu hi

theorem GradientSlab.marginalSobolevError_le_of_score (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (hc : 0 < c) (ht : 0 ≤ t)
    (hs : ScoreSlab r t c M) (hv : ReferenceVersion r v t c) (hB : 0 ≤ B)
    (hu : essentialMarginalError k ρ r t ≤ ENNReal.ofReal B) (hi : fisherIntegral ρ w e r t ≤ I) :
    marginalSobolevError k ρ w e r t ≤
      ENNReal.ofReal (t * B + k * (√t * √I + t * B * (d * (M / c)))) := by
  have hL : 0 ≤ (d : ℝ) * (M / c) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hs.nonneg hc.le)
  have hb := h.marginalDerivativeError_le_of_score e hex hc ht hs hv hB hu hi
  have hq := hv.tensor_probability ht hs.measurable k
  refine (JabinWang.marginalSobolevError_le h.probability ht hq hB hu).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ENNReal.ofReal_natCast]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (zero_le _))

theorem GradientSlab.marginalSobolevError_le (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (hc : 0 < c) (ht : 0 ≤ t)
    (hs : SobolevSlab r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t c M)
    (hM : 0 ≤ M) (hv : ReferenceVersion r v t c) (hB : 0 ≤ B)
    (hu : essentialMarginalError k ρ r t ≤ ENNReal.ofReal B) (hi : fisherIntegral ρ w e r t ≤ I) :
    marginalSobolevError k ρ w e r t ≤
      ENNReal.ofReal (t * B + k * (√t * √I + t * B * (d * (FirstOrder.size r t / c)))) :=
  GradientSlab.marginalSobolevError_le_of_score e h hex hc ht (hs.score hM) hv hB hu hi

end JabinWang
