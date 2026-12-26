import JabinWang.UniformEstimate

/-!
# Uniform entropy errors on a closed time interval

The genuine supremum for selected probability laws bounds the essential
supremum for the original versions. Under the two inverse particle count
hypotheses, the estimate gives an explicit rate for both.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {f : Cell d → ℝ} {κ : KernelDistribution d} {t σ σN c M K H H₀ S D G : ℝ}

noncomputable def intervalKL (q : ℝ → (Fin N → Cell d) → ℝ) (v : ℝ → Cell d → ℝ)
    (t : ℝ) : ℝ≥0∞ :=
  ⨆ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s)

noncomputable def essentialKL (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (t : ℝ) : ℝ≥0∞ :=
  essSup (fun s => particleKL (torusVolume d) (ρ s) (r s)) (volume.restrict (Icc 0 t))

theorem particleKL_le_intervalKL {s : ℝ} (hs : s ∈ Icc 0 t) :
    particleKL (torusVolume d) (q s) (v s) ≤ intervalKL q v t :=
  le_iSup₂_of_le s hs le_rfl

theorem essentialKL_le_intervalKL (hv : ReferenceVersion r v t c) (hq : ParticleVersion ρ q t) :
    essentialKL ρ r t ≤ intervalKL q v t := by
  apply essSup_le_of_ae_le
  filter_upwards [hv.agree, hq.agree, ae_restrict_mem measurableSet_Icc] with s he he' hs
  exact (particleKL_congr he'
    (show r s =ᵐ[torusVolume d] v s from ae_restrict_of_ae he.symm)).le.trans
      (particleKL_le_intervalKL hs)

theorem UniformEstimate.intervalKL_le (hu : UniformEstimate ρ q r v κ f t σ σN c)
    (hσ : 0 < σ) (hH : 0 ≤ H)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal H)
    (hD : divergenceCost σ σN (divergenceSize f) ≤ D) (hG : FirstOrder.size r t ≤ G) :
    let M := FirstOrder.uniformCoefficient d σ H D c G
    let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
    intervalKL q v t ≤ ENNReal.ofReal (entropyUpperBound N H₀.toReal M (kernelNorm κ) σ σN t) :=
  iSup₂_le (hu.interval hσ hH h0 hD hG)

noncomputable def entropyRateConstant (H S M K t : ℝ) : ℝ :=
  Real.exp (M * (K + K ^ 2) * t) * (H + 1 + M * (1 + t * (1 + K ^ 2)) * S)

theorem entropyRateConstant_nonneg (ht : 0 ≤ t) (hH : 0 ≤ H) (hS : 0 ≤ S) (hM : 0 ≤ M) :
    0 ≤ entropyRateConstant H S M K t := by
  unfold entropyRateConstant
  positivity

theorem entropyUpperBound_rate (ht : 0 ≤ t) (hM : 0 ≤ M)
    (h0 : H₀ ≤ H / N) (hS : |σ - σN| ≤ S / N) :
    entropyUpperBound N H₀ M K σ σN t ≤ entropyRateConstant H S M K t / N := by
  unfold entropyUpperBound entropyRateConstant
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0 le_rfl)
    (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ M * (1 + t * (1 + K ^ 2)))))
    (Real.exp_pos _).le).trans_eq ?_
  ring

theorem UniformEstimate.rate (hu : UniformEstimate ρ q r v κ f t σ σN c)
    (hN : 0 < N) (ht : 0 ≤ t) (hσ : 0 < σ) (hH : 0 ≤ H)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hS : |σ - σN| ≤ S / N) (hD : divergenceCost σ σN (divergenceSize f) ≤ D)
    (hG : FirstOrder.size r t ≤ G) :
    let M := FirstOrder.uniformCoefficient d σ H D c G
    intervalKL q v t ≤ ENNReal.ofReal (entropyRateConstant H S M (kernelNorm κ) t / N) := by
  intro M
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hh := h0.trans (ENNReal.ofReal_le_ofReal (div_le_self hH hn))
  have hi : (particleKL (torusVolume d) (ρ 0) (r 0)).toReal ≤ H / N :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h0).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hm : 0 ≤ M := FirstOrder.uniformCoefficient_nonneg hσ hH
    ((divergenceCost_nonneg ENNReal.toReal_nonneg).trans hD)
  exact (hu.intervalKL_le hσ hH hh hD hG).trans (ENNReal.ofReal_le_ofReal
    (entropyUpperBound_rate ht hm hi hS))

/-- Scalar limit with a fixed coefficient. Initial values may be infinite
for a finite number of particle counts. -/
theorem tendsto_entropyUpperBound {h : ℕ → ℝ≥0∞} {τ : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 σ)) (M K t : ℝ) :
    Tendsto (fun N => ENNReal.ofReal (entropyUpperBound N (h N).toReal M K σ (τ N) t))
      atTop (𝓝 0) := by
  have hinit : Tendsto (fun N => (h N).toReal) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh
  have hd : Tendsto (fun N => |σ - τ N|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := σ)).sub hτ).abs
  simpa [entropyUpperBound] using ENNReal.tendsto_ofReal
    (((hinit.add tendsto_one_div_atTop_nhds_zero_nat).add
      (hd.const_mul (M * (1 + t * (1 + K ^ 2))))).const_mul (Real.exp (M * (K + K ^ 2) * t)))

end JabinWang
