import JabinWang.FrobeniusSplit

/-!
# Separating linear and quadratic dependence in (42)
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder
variable {R A G J K : ℝ}

/-- The two coefficients before passing to one common constant. -/
noncomputable def splitLinear (d : ℕ) (c G A : ℝ) : ℝ :=
  32 * Real.exp 1 ^ 2 * ((1 + 2 * d) * (A / c) + 3 * (G / c))

noncomputable def splitQuadratic (d : ℕ) (β c G : ℝ) : ℝ :=
  32 * Real.exp 1 ^ 2 * ((d : ℝ) ^ 3 * (G / c) ^ 2 / β * (1 + 2 * d) ^ 2 + d / β)

theorem splitCost_mono (hβ : 0 < β) (hc : 0 < c) (hG : 0 ≤ G) (hA : 0 ≤ A)
    {V L D : ℝ}
    (hv : 0 ≤ V) (hd : 0 ≤ D)
    (h₁ : V ≤ (1 + 2 * d) * K) (h₂ : L ≤ 2 * K) (h₃ : D ≤ K) :
    32 * Real.exp 1 ^ 2 * (lemma3Cost d β c G A V 0 + lemma4Cost d β c G L D) ≤
      splitLinear d c G A * K + splitQuadratic d β c G * K ^ 2 := by
  refine le_trans (b := 32 * Real.exp 1 ^ 2 *
    (lemma3Cost d β c G A ((1 + 2 * d) * K) 0 + lemma4Cost d β c G (2 * K) K)) ?_ ?_
  · unfold lemma3Cost lemma4Cost
    gcongr
  · unfold lemma3Cost lemma4Cost splitLinear splitQuadratic
    exact le_of_eq (by ring)

theorem FrobeniusSplit.polynomial (h : FrobeniusSplit κ W U B)
    (r : ℝ → Cell d → ℝ) (T : ℝ) (hβ : 0 < β) (hc : 0 < c) :
    equation41Cost κ U r T β c ≤
      splitLinear d c (gradientMaximum r T).toReal (curvatureRate r T).toReal *
        frobeniusKernelNorm κ +
      splitQuadratic d β c (gradientMaximum r T).toReal * frobeniusKernelNorm κ ^ 2 :=
  splitCost_mono hβ hc ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (frobeniusNegativeNorm_nonneg _)
    (frobeniusNegativeNorm_nonneg _) h.remainder_le h.velocity_le
    (le_add_of_nonneg_left (frobeniusNegativeNorm_nonneg _))
end JabinWang
