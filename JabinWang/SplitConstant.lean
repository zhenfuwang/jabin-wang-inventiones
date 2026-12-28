import JabinWang.SplitPolynomial

/-!
# One explicit constant for the two terms in (42)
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

/-- The first argument after the diffusion lower bound is the initial
Boltzmann entropy per particle, and D is the L∞ norm of div F. -/
noncomputable def equation42Constant (d : ℕ) (β E₀ D c G A : ℝ) : ℝ :=
  max (max (max (2 * E₀ / β) (2 * (G / c) ^ 2 + 2 * D / β)) (1 / β ^ 2))
    (max (splitLinear d c G A) (splitQuadratic d β c G))

theorem equation42Constant_spec (d : ℕ) (β E₀ D c G A : ℝ) :
    let M := equation42Constant d β E₀ D c G A
    0 ≤ M ∧ 2 * E₀ / β ≤ M ∧ 2 * (G / c) ^ 2 + 2 * D / β ≤ M ∧
      1 / β ^ 2 ≤ M ∧ splitLinear d c G A ≤ M ∧ splitQuadratic d β c G ≤ M := by
  have hb : 1 / β ^ 2 ≤ equation42Constant d β E₀ D c G A :=
    (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨(by positivity : (0:ℝ) ≤ 1 / β ^ 2).trans hb,
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),hb,
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩

noncomputable def splitConstant (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (r : ℝ → Cell d → ℝ) (f : Cell d → ℝ) (T β c : ℝ) : ℝ :=
  equation42Constant d β (initialBoltzmann ρ / N) (divergenceSize f) c
    (gradientMaximum r T).toReal (curvatureRate r T).toReal

theorem splitConstant_nonneg (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (r : ℝ → Cell d → ℝ) (f : Cell d → ℝ) (T β c : ℝ) :
    0 ≤ splitConstant ρ r f T β c :=
  (equation42Constant_spec _ _ _ _ _ _ _).1

theorem FrobeniusSplit.coefficient (h : FrobeniusSplit κ W U B)
    (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ) (f : Cell d → ℝ)
    (T : ℝ) (hβ : 0 < β) (hc : 0 < c) :
    equation41Cost κ U r T β c ≤
      splitConstant ρ r f T β c * (frobeniusKernelNorm κ + frobeniusKernelNorm κ ^ 2) := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := equation42Constant_spec d β (initialBoltzmann ρ / N)
    (divergenceSize f) c (gradientMaximum r T).toReal (curvatureRate r T).toReal
  rw [mul_add]
  exact (h.polynomial r T hβ hc).trans (add_le_add
    (mul_le_mul_of_nonneg_right h₁ (frobeniusKernelNorm_nonneg κ))
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
end JabinWang
