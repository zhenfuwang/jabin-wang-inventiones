import Checks.FirstOrder
import JabinWang.Definition2Traces

/-!
# Theorem 1 with an invalid value on an exceptional slice

The solution is the uniform flow in an unbounded shear. Assigning the
value -1 to the whole terminal slice preserves all distributional data.
The theorem reconstructs the uniform law there, along with equation (6),
the entropy inequality and the closed-interval bound.
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter

theorem shear_exceptional_slice {N : ℕ} {t σ : ℝ} (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) :
    let ρ := fun (s : ℝ) (_ : Fin N → Cell 2) => if s = t then (-1 : ℝ) else 1
    let F := shearField singularProfile
    ρ t = (fun _ => -1) ∧ WeakEntropySolution ρ 0 shearBasis F 0 0 σ t ∧
      ∃ q : ℝ → (Fin N → Cell 2) → ℝ, InteriorEntropySolution q 0 shearBasis F 0 0 σ t ∧
        (∀ s ∈ Icc 0 t, q s =ᵐ[Measure.pi (fun _ => torusVolume 2)] (fun _ => 1)) ∧
        ∀ s ∈ Icc 0 t, EntropyAt (q s) (fun _ => 1) (1 / N) := by
  intro ρ F
  let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
  have hv : ParticleVersion p ρ t := by
    refine ⟨measurable_const, Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      measurable_const measurable_const, ?_, ?_⟩
    · simp [ρ, p, ht.ne]
    · filter_upwards [ae_restrict_of_ae hne] with s hs
      simp [ρ, p, hs]
  have hk : NegSobolev (0 : KernelDistribution 2) := ⟨0, zero_size (Fin 2)⟩
  have hd : NegSobolev (kernelDiv (0 : KernelDistribution 2)) := by
    have he : kernelDiv (0 : KernelDistribution 2) = 0 := by
      funext i φ
      simp [kernelDiv]
    rw [he]
    exact ⟨0, zero_size Unit⟩
  have hsol : WeakEntropySolution ρ 0 shearBasis F 0 0 σ t :=
    ((singularShear_solution N ht.le σ).interior.weak ht.le).congr ht.le hv
  have h := theorem1_definition2 hN ht hσ le_rfl zero_lt_one
    (EuclideanSpace.basisFun (Fin 2) ℝ) hk hd (singularShear_current N).1
    (uniform_reference 2 t) (singularShear_torusFlux hk σ t).1.interior hsol
  obtain ⟨v, q, hr, _, _, hq, _, hc, _⟩ := h.traces
  refine ⟨by simp [ρ], hsol, q, hq, ?_, ?_⟩
  · intro s hs
    refine hc.eq_of_jointConvergence hs ?_
    intro φ _
    exact tendsto_const_nhds.congr' (hv.pairing s φ)
  · intro s hs
    have ha := hc.estimate s hs
    rw [hr.eq_of_continuous ht continuousOn_const hr.agree hs, ← hv.upper] at ha
    have hz := (zero_kernel_split (d := 2)).1
    simpa [FirstOrder.upper, entropyUpperBound, hz, p, particleEntropy,
      normalizedRelativeEntropy, productDensity] using ha

end JabinWang.Checks
