import JabinWang.UniformCoefficient

/-!
# A single estimate for all initial entropy bounds

The same particle trace can be used for any choice of the common input
bounds. The upper bound keeps the actual initial KL divergence and the
actual diffusivity mismatch for the given particle count.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {r v u : ℝ → Cell d → ℝ} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {σ σN t s c H D G M : ℝ}

theorem ReferenceVersion.unique (hv : ReferenceVersion r v t c) (hu : ReferenceVersion r u t c)
    (ht : 0 < t) : EqOn v u (Icc 0 t) :=
  hv.eq_of_continuous ht hu.continuous ((hv.agree.and hu.agree).mono fun _ h =>
    h.1.trans h.2.symm)

/-- Compare against a common coefficient without replacing the initial
relative entropy in the estimate by the common bound. -/
theorem FirstOrder.extendedUpper_le (hv : ReferenceVersion r v t c)
    (ht : 0 ≤ t) (hN : 0 < N) (hσ : 0 < σ) (hρ : ProbabilityData ρ t)
    (hkl : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞)
    (hM : coefficient ρ r f t σ σN c ≤ M) (hs : 0 ≤ s) :
    extendedUpper ρ r κ f t σ σN c s ≤ ENNReal.ofReal
      (entropyUpperBound N (particleKL (torusVolume d) (ρ 0) (r 0)).toReal M
        (kernelNorm κ) σ σN s) := by
  have hi := hv.initial_kl ht hN hρ
  rw [extendedUpper_eq hN ht hσ hs hv hρ (hi.1.mp hkl), upper, ← hi.2]
  apply ENNReal.ofReal_le_ofReal
  apply entropyUpperBound_mono hM (kernelNorm_nonneg κ) hs
  have hm : 0 ≤ coefficient ρ r f t σ σN c := coefficient_nonneg hσ hρ
  unfold entropyUpperBound
  positivity

/-- A family of estimates for a fixed pair of representatives, with
the input bounds quantified after the choice of traces. -/
def UniformEstimate (ρ q : ℝ → (Fin N → Cell d) → ℝ) (r v : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (t σ σN c : ℝ) : Prop :=
  let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
  ∀ H D G, 0 ≤ H → H₀ ≤ ENNReal.ofReal H →
    divergenceCost σ σN (divergenceSize f) ≤ D → FirstOrder.size r t ≤ G →
    let M := FirstOrder.uniformCoefficient d σ H D c G
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      ENNReal.ofReal (entropyUpperBound N H₀.toReal M (kernelNorm κ) σ σN s)

theorem uniformEstimate_of_bound (hv : ReferenceVersion r v t c)
    (ht : 0 < t) (hN : 0 < N) (hσ : 0 < σ) (hc : 0 < c) (hρ : ProbabilityData ρ t)
    (hb : FirstOrderBound r (kernelFields 0 0 (canonicalGrad r) (canonicalHess r))
      t (FirstOrder.size r t))
    (hu : ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f t σ σN c s) :
    UniformEstimate ρ q r v κ f t σ σN c := by
  unfold UniformEstimate
  intro H₀ H D G hH h0 hD hG M s hs
  exact (hu s hs).trans (FirstOrder.extendedUpper_le hv ht.le hN hσ hρ
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0)
    (FirstOrder.coefficient_le_uniform hv ht hN hσ hc hρ hb hG hD hH h0) hs.1)

theorem UniformEstimate.inequality (hu : UniformEstimate ρ q r v κ f t σ σN c)
    (hv : ReferenceVersion r v t c) (hq : ParticleVersion ρ q t)
    (hH : 0 ≤ H) (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal H)
    (hD : divergenceCost σ σN (divergenceSize f) ≤ D) (hG : FirstOrder.size r t ≤ G) :
    let M := FirstOrder.uniformCoefficient d σ H D c G
    let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleKL (torusVolume d) (ρ s) (r s) ≤
      ENNReal.ofReal (entropyUpperBound N H₀.toReal M (kernelNorm κ) σ σN s) := by
  intro M H₀
  filter_upwards [hv.agree, hq.agree, ae_restrict_mem measurableSet_Icc] with s he he' hs
  rw [particleKL_congr he' (show r s =ᵐ[torusVolume d] v s from ae_restrict_of_ae he.symm)]
  exact hu H D G hH h0 hD hG s hs

theorem entropyUpperBound_time {K : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hs : s ∈ Icc 0 t) :
    entropyUpperBound N H M K σ σN s ≤ entropyUpperBound N H M K σ σN t := by
  obtain ⟨hs, hst⟩ := hs
  have ht := hs.trans hst
  unfold entropyUpperBound
  gcongr

theorem UniformEstimate.interval (hu : UniformEstimate ρ q r v κ f t σ σN c)
    (hσ : 0 < σ) (hH : 0 ≤ H)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal H)
    (hD : divergenceCost σ σN (divergenceSize f) ≤ D) (hG : FirstOrder.size r t ≤ G) :
    let M := FirstOrder.uniformCoefficient d σ H D c G
    let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
    ∀ s ∈ Icc 0 t, particleKL (torusVolume d) (q s) (v s) ≤
      ENNReal.ofReal (entropyUpperBound N H₀.toReal M (kernelNorm κ) σ σN t) := by
  intro M H₀ s hs
  have hm : 0 ≤ M := FirstOrder.uniformCoefficient_nonneg hσ hH
    ((divergenceCost_nonneg ENNReal.toReal_nonneg).trans hD)
  exact (hu H D G hH h0 hD hG s hs).trans (ENNReal.ofReal_le_ofReal
    (entropyUpperBound_time ENNReal.toReal_nonneg hm (kernelNorm_nonneg κ) hs))

end JabinWang
