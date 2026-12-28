import Checks.SkewTransfer
import Checks.IncompressibleEnergy
import JabinWang.Proposition1Skew

/-!
# Entropy and pair bounds with two interfaces and a line interaction
-/

namespace JabinWang

namespace Checks.SkewStrip

open MeasureTheory Filter Set Inviscid Skew StripCollision
open scoped ENNReal RealInnerProductSpace

noncomputable section

open Existence InitialShear

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

open Real

theorem entropy_ceiling {N : ℕ} (hN : 0 < N) :
    logPairing (base N 2) (initial N 1) (initial N 1) ≤ 1 - log 2 := by
  have h := finite hN (1 : Fin 2)
  have he := (absoluteKL_formula h.1.nonneg h.1.mass).2
  rw [logPairing,← he]
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2
  rwa [ENNReal.toReal_ofReal (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])]
    at hi

/-- One law works for the centered and uncentered representations.
The divergence terms vanish, and the pair estimate has the exact
factor one half from the negative norm of the line interaction. -/
theorem estimates {N : ℕ} {σ τ T : ℝ} (hN : 0 < N) (hT : 0 < T)
    (hσ : 0 < σ) (hle : σ ≤ τ) :
    ∃ A : Potential 2, ∃ q w,
      Skew.Proposition1Solution (strip.add A) (initial N 1) q w shearBasis meanField 0
        lineKernel σ τ T ∧
      Skew.Proposition1Solution strip (initial N 1) q w shearBasis
        (shearField singularProfile) 0 lineKernel σ τ T ∧
      (∀ s ∈ Icc 0 T, (∫ x, q s x * log (q s x) ∂base N 2) +
        τ / 2 * (∑ i, ∫ z, ‖w i z‖ ^ 2 / q z.1 z.2 ∂region N 2 s) ≤ 1 - log 2) ∧
      ∀ {φ : ℝ → (Fin 2 → Cell 2) → ℝ} {D : Fin 2 → ℝ → (Fin 2 → Cell 2) → ℝ} {M : ℝ → ℝ},
        PairSobolev φ D M T → ∀ s ∈ Icc 0 T, ∀ a : Fin 2 ↪ Fin N,
          PairProduct (marginalLaw q s a) φ lineKernel ∧
          pairKernelNorm (marginalLaw q s a) φ lineKernel ≤
            1 / 2 * (1 + s + 2 / (N * σ) * (1 - log 2)) := by
  obtain ⟨A,q,w,_,hm,hq,_,_,_⟩ := recoding hN hT hσ hle
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hp := hq.proposition1 hN hσ hle e lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current N).1
  have hz := lineKernel_solenoidal.frobenius_zero
  refine ⟨A,q,w,hm.proposition1 hN hσ hle e lineKernel_mem lineKernel_solenoidal.div_mem
    mean_divergence,hp,?_,?_⟩
  · intro s hs
    have hb := (hp.nine s hs).2
    simp only [hz,divergenceSize] at hb
    exact (by simpa using hb : _ ≤ (∫ x, initial N 1 x * log (initial N 1 x)
      ∂base N 2)).trans (entropy_ceiling hN)
  intro φ D M hφ s hs a
  have hu := hp.ten hφ s hs
  refine ⟨hu.product a,?_⟩
  have hb := (hu.individual (symmetric _ _) a).1
  simp [fisherBudget,hz,lineKernel_frobenius,divergenceSize] at hb
  refine hb.trans ?_
  rw [one_div]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (entropy_ceiling hN) (by positivity))) (by norm_num)

end

end Checks.SkewStrip

end JabinWang
