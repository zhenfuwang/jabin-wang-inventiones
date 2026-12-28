import JabinWang.FirstOrderSlab
import JabinWang.Equation42

/-!
# The kernel polynomial at first order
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

noncomputable def w1Linear (d : ℕ) (L : ℝ) : ℝ :=
  96 * Real.exp 1 ^ 2 * (d : ℝ) ^ 2 * L ^ 2

noncomputable def w1Quadratic (d : ℕ) (β L : ℝ) : ℝ :=
  64 * Real.exp 1 ^ 2 / β * ((d : ℝ) ^ 3 * L ^ 2 + d)

theorem firstOrderCost_polynomial (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hβ : 0 < β) (L : ℝ) :
    let K := frobeniusKernelNorm κ
    firstOrderCost κ β L ≤ w1Linear d L * K + w1Quadratic d β L * K ^ 2 := by
  intro K
  have hD := negativeNorm_nonneg (kernelDiv κ)
  have h₀ := negativeNorm_nonneg κ
  have hK : kernelNorm κ ≤ K := kernelNorm_le_frobeniusKernelNorm hk hd
  have h₁ : negativeNorm κ + 2 * negativeNorm (kernelDiv κ) ≤ 2 * K := by
    unfold kernelNorm at hK
    linarith only [h₀,hK]
  have h₂ : 2 * negativeNorm (kernelDiv κ) ≤ 2 * K :=
    (le_add_of_nonneg_left h₀).trans h₁
  calc
    _ ≤ matrixScoreCost d β L (2*K) + vectorScoreCost d β (2*K) := by
      unfold firstOrderCost matrixScoreCost vectorScoreCost
      gcongr
    _ = _ := by
      unfold matrixScoreCost vectorScoreCost w1Linear w1Quadratic
      ring

noncomputable def w1InteractionRate (d : ℕ) (β L : ℝ) :=
  max (w1Linear d L) (w1Quadratic d β L)

noncomputable def w1SplitRate (d : ℕ) (H V β L : ℝ) :=
  max (max (max (2 * H / β) (2 * L ^ 2 + 2 * V / β)) (1 / β ^ 2)) (w1InteractionRate d β L)

/-- Dependence on the two diffusivities, a positive floor, the initial entropy
per particle, divergence size and gradient to density ratio. -/
noncomputable def w1Rate (d : ℕ) (σ τ β H V L : ℝ) :=
  if σ = τ then w1InteractionRate d β L else w1SplitRate d H V β L

theorem w1Rate_mono (d : ℕ) (σ τ H V : ℝ) {X Y : ℝ}
    (hβ : 0 < β) (hX : 0 ≤ X) (hXY : X ≤ Y) :
    w1Rate d σ τ β H V X ≤ w1Rate d σ τ β H V Y := by
  unfold w1Rate w1SplitRate w1InteractionRate w1Linear w1Quadratic
  split <;> gcongr

/-- This constant involves no Hessian rate. It depends on the external
field only through the norm of its divergence. -/
noncomputable def w1SplitConstant (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (r : ℝ → Cell d → ℝ) (f : Cell d → ℝ) (T β c : ℝ) : ℝ :=
  w1SplitRate d (initialBoltzmann ρ / N) (divergenceSize f) β ((gradientMaximum r T).toReal / c)

theorem w1_majorant (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (f : Cell d → ℝ) (T c : ℝ) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hβ : 0 < β) :
    EntropyMajorant ρ r κ f T σ τ β c (firstOrderCost κ β ((gradientMaximum r T).toReal / c))
      (w1SplitConstant ρ r f T β c) := by
  let M := w1SplitConstant ρ r f T β c
  let L := (gradientMaximum r T).toReal / c
  have hb : 1 / β ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨(by positivity : (0:ℝ) ≤ 1 / β ^ 2).trans hb,fun _ => ⟨
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),hb⟩,?_⟩
  have hl : w1Linear d L ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hq : w1Quadratic d β L ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  rw [mul_add]
  exact (firstOrderCost_polynomial hk hd hβ L).trans (add_le_add
    (mul_le_mul_of_nonneg_right hl (frobeniusKernelNorm_nonneg κ))
    (mul_le_mul_of_nonneg_right hq (sq_nonneg _)))

/-- In the matched case only the coefficient of the interaction is
needed. Neither initial entropy nor the external divergence appears. -/
noncomputable def w1MatchedConstant (r : ℝ → Cell d → ℝ) (T β c : ℝ) : ℝ :=
  w1InteractionRate d β ((gradientMaximum r T).toReal / c)

noncomputable def w1ComparisonConstant (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (r : ℝ → Cell d → ℝ) (f : Cell d → ℝ) (T σ τ β c : ℝ) : ℝ :=
  if σ = τ then w1MatchedConstant r T β c else w1SplitConstant ρ r f T β c

theorem w1_comparison_majorant (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (f : Cell d → ℝ) (T σ τ c : ℝ) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hβ : 0 < β) :
    EntropyMajorant ρ r κ f T σ τ β c (firstOrderCost κ β ((gradientMaximum r T).toReal / c))
      (w1ComparisonConstant ρ r f T σ τ β c) := by
  unfold w1ComparisonConstant
  split
  · rename_i he
    let L := (gradientMaximum r T).toReal / c
    have hn : 0 ≤ w1Linear d L := by unfold w1Linear; positivity
    refine ⟨hn.trans (le_max_left _ _),fun h => (h he).elim,?_⟩
    rw [mul_add]
    exact (firstOrderCost_polynomial hk hd hβ L).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (frobeniusKernelNorm_nonneg κ))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  exact w1_majorant ρ r f T c hk hd hβ
end JabinWang
