import JabinWang.Theorem1Traces
import Checks.Uniform.Law
import Checks.Flux
import Checks.NegativeSobolev

/-!
# Tests of the finite-exponent and continuous-trace versions of Theorem 1
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

/-- The uniform reference meets the original all-exponents hypothesis. -/
theorem uniform_reference (d : ℕ) (t : ℝ) :
    TorusReference (fun _ (_ : Cell d) => 1) t 1 := by
  refine ⟨measurable_const, fun _ _ => rfl, by simp,
    ae_of_all _ fun _ => ae_of_all _ fun _ => le_rfl, ?_⟩
  intro p hp
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have ho : CellLpAt (fun _ : Cell d => 1) (ENNReal.ofReal p) 1 := by
    refine ⟨measurable_const, fun _ _ => rfl, memLp_const _, ?_⟩
    rw [eLpNorm_const' _ (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top]
    simp
  have hz : CellLpAt (fun _ : Cell d => 0) (ENNReal.ofReal p) 1 :=
    ⟨measurable_const, fun _ _ => rfl, memLp_const _, by simp⟩
  refine ⟨1, zero_le_one, ae_of_all _ fun _ => ⟨ho, 0, 0, ?_, ?_⟩⟩
  · intro j
    refine ⟨hz, fun ψ hψ => ?_⟩
    simp [hψ.integral_partial j]
  · exact fun _ => ⟨hz, fun _ _ => by simp⟩

/-- The single finite exponent suffices even when no other exponent
is supplied to the theorem. -/
example {N d : ℕ} {t σ σN c : ℝ}
    {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : Fin N → ℝ × (Fin N → Cell d) → E}
    {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c {referenceExponent d})
    (heq : SpaceTimeFluxEquation κ F r e σ t)
    (hsol : SpaceTimeEntropySolution ρ w e F f κ σN t) :
    FirstOrder.Estimate ρ r κ f t σ σN c :=
  theorem1_of_exponent hN ht hσ hσN hc e hk hd hF hr (mem_singleton _) heq hsol

/-- Remark 2 holds as an equality of coefficients. -/
example {N d : ℕ} (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (f g : Cell d → ℝ) (t σ c : ℝ) :
    FirstOrder.coefficient ρ r f t σ σ c = FirstOrder.coefficient ρ r g t σ σ c := by
  simp only [FirstOrder.coefficient, divergenceCost_same]

/-- No solution data are assumed in this pointwise test. The prescribed
traces of the uniform laws include the terminal time. -/
theorem shear_continuous_bound {N : ℕ} {t σ : ℝ}
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) :
    ∀ s ∈ Icc 0 t, particleEntropy (N := N) (torusVolume 2) (fun _ => 1) (fun _ => 1) ≤
      1 / N := by
  have hk : NegSobolev (0 : KernelDistribution 2) := ⟨0, zero_size (Fin 2)⟩
  have hd : NegSobolev (kernelDiv (0 : KernelDistribution 2)) := by
    have he : kernelDiv (0 : KernelDistribution 2) = 0 := by
      funext i φ
      simp [kernelDiv]
    rw [he]
    exact ⟨0, zero_size Unit⟩
  have hr := uniform_reference 2 t
  have hF := (singularShear_current N).1
  have heq := (torusFlux_iff_spaceTime ht (hr.data (referenceExponent_mem 2)).1 hk hd
    shearBasis_orthonormal hF).mp (singularShear_torusFlux hk σ t).1
  have h := theorem1_continuous hN ht hσ le_rfl zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
    hk hd hF hr heq (singularShear_solution N ht.le σ) continuousOn_const
    (fun _ _ => continuousOn_const)
  intro s hs
  have hz := (zero_kernel_split (d := 2)).1
  simpa only [FirstOrder.upper, entropyUpperBound, hz, zero_pow (by decide : 2 ≠ 0),
    add_zero, mul_zero, zero_mul, Real.exp_zero, one_mul, sub_self, abs_zero,
    particleEntropy, normalizedRelativeEntropy, productDensity, Finset.prod_const_one,
    div_one, Real.log_one, integral_zero, zero_div, zero_add] using (h s hs).2

end JabinWang.Checks
