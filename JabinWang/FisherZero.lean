import JabinWang.FisherInput
import JabinWang.Noninteracting

/-!
# Full dissipation at zero interaction

When the kernel norm vanishes, the growth factor does not depend on
the positive coefficient reserved for the spatial interaction. Let
this coefficient tend to zero. With matching diffusivities the whole
particle diffusivity remains in front of the relative Fisher integral.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {f : Cell d → ℝ} {κ : KernelDistribution d} {t s σ σN c : ℝ}

theorem FisherEstimate.no_interaction (h : FisherEstimate ρ q w e r v κ f t σ σN c)
    (hσN : 0 < σN) (hk : kernelNorm κ = 0) (hs : s ∈ Icc 0 t) :
    let L := d * (FirstOrder.size r t / c)
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ σN s / N +
      diffusionWeight σ σN * fisherIntegral ρ w e r s ≤
        particleEntropy (torusVolume d) (ρ 0) (r 0) + viscosityRate σ σN L * s := by
  intro L
  let C := particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ σN s / N
  let F := fisherIntegral ρ w e r s
  let g := fun θ => C + (diffusionWeight σ σN - θ / 2) * F
  have hc : Continuous g := by unfold g; fun_prop
  have hl : Tendsto g (𝓝[>] 0) (𝓝 (C + diffusionWeight σ σN * F)) := by
    simpa only [g, zero_div, sub_zero] using (hc.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hσN)]
    with θ hθ hle
  have ha := h.bound θ hθ (le_of_lt hle) s hs
  simp only [FirstOrder.quadraticUpper, shiftedUpper, FirstOrder.quadraticGrowth,
    hk, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_mul, Real.exp_zero, one_mul] at ha
  unfold g C F L
  linarith only [ha]

theorem FisherEstimate.equal_diffusion (h : FisherEstimate ρ q w e r v κ f t σ σ c)
    (hσ : 0 < σ) (hk : kernelNorm κ = 0) (hs : s ∈ Icc 0 t) :
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ σ s / N +
      σ * fisherIntegral ρ w e r s ≤ particleEntropy (torusVolume d) (ρ 0) (r 0) := by
  simpa [diffusionWeight, viscosityRate] using h.no_interaction hσ hk hs

theorem RelativeFisherData.eq_of_zero (h : RelativeFisherData ρ w e r t)
    (hN : 0 < N) (hz : fisherIntegral ρ w e r t = 0) (i : Fin N) :
    densityScore ρ w i =ᵐ[particleLaw (Measure.pi fun _ => torusVolume d) ρ t]
      canonicalScore N e r i := by
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ t
  let a := densityScore ρ w - canonicalScore N e r
  have hi : Integrable (fun z => ‖a i z‖ ^ 2) μ :=
    ((h.particle i).sub (h.reference i)).integrable_norm_pow (p := 2) (by decide)
  have he : scoreEnergy μ a = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne'
  have hj : (∫ z, ‖a i z‖ ^ 2 ∂μ) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => integral_nonneg (μ := μ) (fun z => sq_nonneg ‖a j z‖))).mp he i
        (Finset.mem_univ _)
  have hu := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg ‖a i z‖) hi).mp hj
  filter_upwards [hu] with z hz'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz'))

end JabinWang
