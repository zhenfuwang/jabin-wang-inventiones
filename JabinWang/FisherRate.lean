import JabinWang.Theorem1Fisher
import JabinWang.QuadraticRate

/-!
# An inverse particle count rate for the joint dissipation

If the particle diffusion has a positive lower bound θ, using θ/2
in the growth coefficient leaves at least θ/4 for the relative
Fisher information. The estimate does not require symmetry.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c θ H S s : ℝ}

noncomputable def fisherRateConstant (r : ℝ → Cell d → ℝ) (κ : KernelDistribution d)
    (t c θ H S : ℝ) : ℝ :=
  let G := FirstOrder.size r t
  quadraticRateConstant H S (FirstOrder.quadraticGrowth κ (θ / 2) c G) (d * (G / c)) θ t

theorem fisherRateConstant_nonneg (r : ℝ → Cell d → ℝ) (κ : KernelDistribution d)
    (c : ℝ) (ht : 0 ≤ t) (hθ : 0 < θ) (hH : 0 ≤ H) (hS : 0 ≤ S) :
    0 ≤ fisherRateConstant r κ t c θ H S :=
  quadraticRateConstant_nonneg hH hS
    (FirstOrder.quadraticGrowth_nonneg κ (half_pos hθ) _ _) hθ ht

theorem FisherEstimate.rate (h : FisherEstimate ρ q w e r v κ f t σ σN c)
    (hN : 0 < N) (ht : 0 ≤ t) (hθ : 0 < θ) (hτ : θ ≤ σN)
    (hp : ProbabilityData ρ t) (hv : ReferenceVersion r v t c)
    (hH : 0 ≤ H) (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hS : (σ - σN) ^ 2 ≤ S / N) (hs : s ∈ Icc 0 t) :
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ σN s / N +
      θ / 4 * fisherIntegral ρ w e r s ≤ fisherRateConstant r κ t c θ H S / N := by
  have hz := (hv.initial_kl ht hN hp).2
  have hi := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h0).trans_eq
    (ENNReal.toReal_ofReal (by positivity : 0 ≤ H / N))
  have hσN := hθ.trans_le hτ
  have hh := h.bound (θ / 2) (half_pos hθ) ((half_le_self hθ.le).trans hτ) s hs
  have hwt : θ / 4 ≤ diffusionWeight σ σN - θ / 2 / 2 := by
    linarith only [hτ, half_le_diffusionWeight σ hσN.le]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hwt
    (fisherIntegral_nonneg ρ w e r s))).trans (hh.trans ?_)
  unfold FirstOrder.quadraticUpper fisherRateConstant
  rw [← hz]
  exact (shiftedUpper_time ENNReal.toReal_nonneg
    (FirstOrder.quadraticGrowth_nonneg _ (half_pos hθ) _ _)
    (viscosityRate_nonneg _ _ hσN) hs).trans (shiftedUpper_rate ht hθ hτ hi hS)

/-- A separate estimate for the energy of the original law. -/
theorem FisherEstimate.information_rate (h : FisherEstimate ρ q w e r v κ f t σ σN c)
    (hN : 0 < N) (ht : 0 ≤ t) (hθ : 0 < θ) (hτ : θ ≤ σN)
    (hp : ProbabilityData ρ t) (hv : ReferenceVersion r v t c)
    (hq : EndpointSolution ρ q w e F f κ σN t)
    (hH : 0 ≤ H) (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hS : (σ - σN) ^ 2 ≤ S / N) (hs : s ∈ Icc 0 t) :
    fisherIntegral ρ w e r s ≤ (4 * fisherRateConstant r κ t c θ H S / θ) / N := by
  obtain ⟨_, htr⟩ := hq.traces
  have hn := particleEntropy_nonneg (htr.nonneg s) (htr.mass s hs) (hv.pos hs)
    (hv.density _ hs).2 (htr.reference_endpoint hv.toTraceReference hs).integrable_log_ratio
  have hh := h.rate hN ht hθ hτ hp hv hH h0 hS hs
  have hg := add_nonneg hn (div_nonneg (h.defect.nonneg _ hs) (Nat.cast_nonneg N))
  have hx := (le_add_of_nonneg_left hg).trans hh
  refine (le_div_iff₀' (by positivity : 0 < θ / 4)).mpr hx |>.trans_eq ?_
  ring

end JabinWang
