import Checks.LacunaryFlux
import Checks.LacunaryParticles
import Checks.LacunaryHessian
import Checks.LacunaryEntropy
import JabinWang.Theorem1W1Rate
import JabinWang.Theorem1W1

/-!
# A positive-diffusivity example outside the second-order theory
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


variable {N : ℕ} {θ S : ℝ}

noncomputable def rateConstant (T σ θ S : ℝ) :=
  let G := FirstOrder.size (density σ) T
  let A := FirstOrder.quadraticGrowth lineKernel θ (1/2) G
  quadraticRateConstant (8/49) S A (2 * (G / (1/2))) θ T

theorem singular_data (hT : 0 < T) (hσ : 0 < σ) :
    W1Reference (density σ) T (1/2) (3/2) π ∧
    SpaceTimeFluxEquation lineKernel (shearField singularProfile) (density σ) shearBasis σ T ∧
    (∀ p : ℝ, 1 ≤ p → ¬ TorusReference (density σ) T (1/2) {p}) ∧
    (¬ MemLp (shearField singularProfile) 2 (torusVolume 2)) ∧
    (¬ ∃ g : Cell 2 → ℝ, Integrable g (torusVolume 2) ∧
      ∀ φ, PeriodicTest φ → lineKernel 0 φ = ∫ x, g x * φ x ∂torusVolume 2) ∧
    ∀ s, ∃ x, kernelConvolution lineKernel 0 (density σ s) x ≠ 0 := by
  refine ⟨reference hσ.le T, equation hσ.le hT.le, fun _ hp => not_torus hσ.le hT hp rfl,
    shearField_not_memLp singularProfile_measurable singularProfile_cell_not_memLp,
    lineKernel_not_integrable, fun s => ?_⟩
  by_contra! hn
  have he (x) : density σ s x = 1 := sub_eq_zero.mp ((line_value hσ.le s x).symm.trans (hn x))
  have hm := moment hσ.le s 0
  simp only [he, one_mul, mean] at hm
  exact (div_pos (amplitude_pos σ s 0) (by norm_num : (0:ℝ) < 2)).ne hm

theorem data (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ) (σ : ℝ) :
    EntropySolution (particles T τ N) shearBasis (shearField singularProfile) 0 lineKernel τ T ∧
    ExchangeableOn (particles T τ N) T ∧
    particleKL (torusVolume 2) (particles T τ N 0) (density σ 0) ≤ ENNReal.ofReal (8/49 / N) := by
  refine ⟨solution hT hτ N, symmetric T τ N, ?_⟩
  rw [particles_eq N τ (left_mem_Icc.mpr hT.le)]
  exact initial_rate hN hτ.le σ

/-- The all-time estimates hold for the specified laws, with no reselection
at the exceptional times of Definition 2. -/
theorem comparison (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hτ : 0 < τ) :
    let p := particles T τ N
    QuadraticEstimate p p (density σ) (density σ) lineKernel T σ τ (1/2) ∧
      (σ ≤ τ → ∀ s ∈ Icc 0 T, particleKL (torusVolume 2) (p s) (density σ s) ≤
        FirstOrder.extendedUpper p (density σ) lineKernel 0 T σ τ (1/2) s) := by
  have h := theorem1_w1_continuous hN hT hτ (by norm_num : (0:ℝ) < 1/2)
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current N).1 (reference hσ.le T) (equation hσ.le hT.le).compact
    (solution hT hτ N) (continuous hσ.le).continuousOn (trace hτ.le T N)
  exact ⟨h.1, h.2 hσ⟩

theorem rate (hT : 0 < T) (hσ : 0 < σ) (hθ : 0 < θ)
    (hle : θ ≤ τ) (hS : 0 ≤ S) (hN : 0 < N) (hdiff : (σ - τ)^2 ≤ S / N) :
    let p := particles T τ N
    let L := rateConstant T σ θ S
    intervalKL p (density σ) T ≤ ENNReal.ofReal (L / N) ∧
    (∀ k, 0 < k → intervalMarginalError k p (density σ) T ≤
      ENNReal.ofReal (√(2 * k * L) / √N)) ∧
    (∀ w, CompactEntropySolution p w shearBasis (shearField singularProfile) 0 lineKernel τ T →
      ∀ s ∈ Icc 0 T, fisherIntegral p w shearBasis (density σ) s ≤
        (4 * fisherRateConstant (density σ) lineKernel T (1/2) θ (8/49) S / θ) / N) := by
  have hτ := hθ.trans_le hle
  obtain ⟨hsol, he, hi⟩ := data hN hT hτ σ
  have hb := corollary1_w1_continuous_rate hN hT (by norm_num : (0:ℝ) < 1/2)
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current N).1 (reference hσ.le T) (equation hσ.le hT.le).compact hσ hsol
    hθ hle (by norm_num : (0:ℝ) ≤ 8/49) hS hi hdiff (continuous hσ.le).continuousOn (trace hτ.le T N)
  refine ⟨?_, ?_, fun w hw _ hs => ?_⟩
  · simpa only [rateConstant, Nat.cast_ofNat] using hb.1
  · simpa only [rateConstant, Nat.cast_ofNat] using hb.2 he
  exact theorem1_w1_information_rate hN hT (by norm_num : (0:ℝ) < 1/2)
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current N).1 (reference hσ.le T) (equation hσ.le hT.le).compact hw
    hθ hle (by norm_num : (0:ℝ) ≤ 8/49) hi hdiff hs

end Checks.Lacunary

end JabinWang
