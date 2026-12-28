import Checks.Theorem1Split
import Checks.Lemma2
import JabinWang.Theorem1Original

/-!
# The shifted estimate outside the second-order class
-/

namespace JabinWang

open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace

namespace Checks.Lacunary

variable {N : ℕ} {T s σ τ β : ℝ}

theorem first_order_split (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hβ : 0 < β) (hle : β ≤ τ) :
    let p := particles T τ N
    let M := w1ComparisonConstant p (density σ) 0 T σ τ β (1/2)
    (¬ TorusReference (density σ) T (1/2)) ∧
      ∀ s ∈ Icc 0 T, particleKL (torusVolume 2) (p s) (density σ s) + 1/N ≤
        ENNReal.ofReal (exp (M * (3/4) * s)) *
          (ENNReal.ofReal (8/49 / N) + 1/N + ENNReal.ofReal (M * (1 + s * (5/4)) * |σ-τ|)) := by
  intro p M
  have hτ := hβ.trans_le hle
  obtain ⟨hsol,_,hi⟩ := data hN hT hτ σ
  have ha := theorem1_split_w1_closed hN hT hτ (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem (singularShear_current N).1
    (by norm_num : (0:ℝ) < 1/2) (reference hσ.le T) (equation hσ.le hT.le).compact hsol
  refine ⟨not_torus hσ.le hT (le_refl 1) (mem_Ici.mpr le_rfl),fun s hs => ?_⟩
  have hb := ha.continuous hβ hle (continuous hσ.le).continuousOn (trace hτ.le T N) hs
  dsimp only [shiftedKLUpper] at hb
  rw [Compression.sharp_line,show (1:ℝ)/2 + (1/2)^2 = 3/4 by norm_num,
    show (1:ℝ) + (1/2)^2 = 5/4 by norm_num] at hb
  exact hb.trans (mul_le_mul' le_rfl (add_le_add (add_le_add hi le_rfl) le_rfl))

/-- No initial entropy, particle number or external divergence enters
the exponential rate for equal viscosities. -/
theorem first_order_matched (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hs : s ∈ Icc 0 T) :
    let M := w1MatchedConstant (density σ) T σ (1/2)
    particleKL (torusVolume 2) (particles T σ N s) (density σ s) + 1/N ≤
      ENNReal.ofReal (exp (M * (3/4) * s)) * (ENNReal.ofReal (8/49 / N) + 1/N) := by
  simpa [w1ComparisonConstant] using (first_order_split hN hT hσ hσ le_rfl).2 s hs

end Checks.Lacunary
end JabinWang
