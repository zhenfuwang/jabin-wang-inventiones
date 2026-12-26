import Checks.FirstOrder
import JabinWang.Theorem1Extended

/-!
# Extended-value checks for Theorem 1

Test both vacuum conventions, the infinite initial case, the
zero-length interval, and the proof for a non-square-integrable shear.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

example : fisherIntegrand 0 (0 : ℝ) = 0 := fisherIntegrand_zero 0

example : (∫⁻ _ : Unit, fisherIntegrand 0 (1 : ℝ) ∂Measure.dirac ()) = ∞ := by
  simp [fisherIntegrand_vacuum one_ne_zero]

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {r : ℝ → Cell d → ℝ} {f : Cell d → ℝ} {κ : KernelDistribution d} {t σ σN c s : ℝ}

example (h : particleKL (torusVolume d) (ρ 0) (r 0) = ∞) :
    FirstOrder.extendedUpper ρ r κ f t σ σN c s = ∞ :=
  FirstOrder.extendedUpper_infinite h

example : particleKL (torusVolume d) (ρ 0) (r 0) ≤ FirstOrder.extendedUpper ρ r κ f 0 σ σN c 0 :=
  theorem1_extended_zero 0 (left_mem_Icc.mpr le_rfl)

/-- The common-diffusivity estimate is independent of the divergence norm. -/
example (g : Cell d → ℝ) :
    FirstOrder.extendedUpper ρ r κ f t σ σ c = FirstOrder.extendedUpper ρ r κ g t σ σ c := by
  funext u
  simp only [FirstOrder.extendedUpper, FirstOrder.coefficient, divergenceCost_same]

/-- All solution hypotheses are proved for the shear. Its velocity is
unbounded, the reference is constant and the kernel norm is zero. -/
theorem extended_shear (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) :
    ∀ s ∈ Icc 0 t, particleKL (N := N) (torusVolume 2) (fun _ => 1) (fun _ => 1) ≤ 1 / N := by
  have hk : NegSobolev (0 : KernelDistribution 2) := ⟨0, zero_size (Fin 2)⟩
  have hd : NegSobolev (kernelDiv (0 : KernelDistribution 2)) := by
    have he : kernelDiv (0 : KernelDistribution 2) = 0 := by
      funext i φ
      simp [kernelDiv]
    rw [he]
    exact ⟨0, zero_size Unit⟩
  have hsol := ((singularShear_solution N ht.le σ).interior.weak ht.le).extended hσ
  have h := theorem1_extended_continuous hN ht hσ le_rfl zero_lt_one
    (EuclideanSpace.basisFun (Fin 2) ℝ) hk hd (singularShear_current N).1 (uniform_reference 2 t)
    (singularShear_torusFlux hk σ t).1.interior hsol continuousOn_const
    (fun _ _ => continuousOn_const)
  have hz : particleKL (N := N) (torusVolume 2) (fun _ => 1) (fun _ => 1) = 0 := by
    simp [particleKL, densityKL, productDensity]
  intro s hs
  simpa only [FirstOrder.extendedUpper, (zero_kernel_split (d := 2)).1,
    zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, zero_mul, Real.exp_zero, one_mul,
    sub_self, abs_zero, ENNReal.ofReal_zero, ENNReal.ofReal_one, hz, zero_add] using h s hs

end JabinWang.Checks
