import JabinWang.EuclideanGradient

/-!
# Fisher projection in the Euclidean Sobolev norm
-/

namespace JabinWang
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {t s c M B I L : ℝ}

/-- Space-time L¹ error of the density plus the L¹ norm of the full
weak gradient. The Euclidean norm over labels is taken at each point. -/
noncomputable def euclideanSobolevError (k : ℕ) (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (r : ℝ → Cell d → ℝ)
    (t : ℝ) : ℝ≥0∞ :=
  let m := torusVolume d
  let ν := configurationMeasure m k t
  ⨆ a : Fin k ↪ Fin N,
    eLpNorm (Function.uncurry (marginalFlow m a ρ) - Function.uncurry (tensorFlow k r)) 1 ν +
      eLpNorm (jointVector (marginalGradient m a w) - jointVector (tensorGradient k e r)) 1 ν

theorem GradientSlab.euclidean_sobolev (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e t) (hex : ExchangeableOn ρ t) (hc : 0 < c) (ht : 0 ≤ t)
    (hs : ScoreSlab r t c M) (hv : ReferenceVersion r v t c) (hk : 0 < k) (hB : 0 ≤ B)
    (hu : essentialMarginalError k ρ r t ≤ ENNReal.ofReal B) (hi : fisherIntegral ρ w e r t ≤ I) :
    euclideanSobolevError k ρ w e r t ≤
      ENNReal.ofReal (t * B + (√t * √(k * I) + t * B * (√k * (d * (M / c))))) := by
  haveI := FiniteDimensional.of_fintype_basis e.toBasis
  haveI := FiniteDimensional.complete ℝ E
  have hM := hs.nonneg
  have hq := hv.tensor_probability ht hs.measurable k
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  apply iSup_le
  intro a
  have ha := h.project a
  have hb := marginal_l1_ae a hu
  apply add_le_add
  · have hj := ha.probability.integrable.sub hq.integrable
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hj]
    exact ENNReal.ofReal_le_ofReal (ha.probability.l1_integral_le hq ht hB hb)
  · have hi' := (h.marginalFisher_le_of_score e hex hc hs hk a).trans hi
    refine (ha.euclidean_derivative e.orthonormal hc ht hs hv hk hB hb).trans ?_
    exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg _)))
      (Real.sqrt_nonneg _)) le_rfl)

end JabinWang
