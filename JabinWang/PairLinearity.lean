import JabinWang.PairProduct
import JabinWang.PairTestSpace

/-!
# Linearity of the distributional product

The canonical regularizations are linear before passage to the limit.
The construction on the full test space also respects almost everywhere
equality under the marginal law.
-/

namespace JabinWang
open MeasureTheory Filter Finset

variable {d : ℕ} {ν : Measure (ℝ × (Fin 2 → Cell d))}
  {φ ψ : ℝ → (Fin 2 → Cell d) → ℝ} {κ : KernelDistribution d} {t : ℝ}

theorem pairKernelAction_congr (κ : KernelDistribution d)
    (h : Function.uncurry φ =ᵐ[ν] Function.uncurry ψ) :
    pairKernelAction ν φ κ = pairKernelAction ν ψ κ := by
  funext i
  unfold pairKernelAction
  congr 1
  funext n
  exact integral_congr_ae (h.mul (ae_eq_refl _))

theorem pairObservable_smul (r : ℝ) (φ : ℝ → (Fin 2 → Cell d) → ℝ) (k : Cell d → ℝ) :
    pairObservable (r • φ) k = fun y => r * pairObservable φ k y := by
  funext y
  simp only [pairObservable, Pi.smul_apply, smul_eq_mul, mul_assoc]

variable (ha : SmoothKernelApproximation (regularizedKernel κ) κ)
include ha

theorem PairKernelLimit.add_eq (h : PairKernelLimit ν φ κ) (k : PairKernelLimit ν ψ κ) :
    pairKernelAction ν (φ + ψ) κ = pairKernelAction ν φ κ + pairKernelAction ν ψ κ := by
  funext i
  obtain ⟨hf, hu⟩ := h _ ha i
  obtain ⟨hg, hv⟩ := k _ ha i
  apply Tendsto.limUnder_eq
  refine (hu.add hv).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← integral_add (hf n) (hg n)]
  simp only [pairObservable, Pi.add_apply, add_mul]

theorem PairKernelLimit.smul_eq (h : PairKernelLimit ν φ κ) (r : ℝ) :
    pairKernelAction ν (r • φ) κ = r • pairKernelAction ν φ κ := by
  funext i
  apply Tendsto.limUnder_eq
  refine ((h _ ha i).2.const_mul r).congr' (Eventually.of_forall fun n => ?_)
  simp only [pairObservable_smul, integral_const_mul]

theorem PairKernelLimit.norm_smul (h : PairKernelLimit ν φ κ) (r : ℝ) :
    pairKernelNorm ν (r • φ) κ = |r| * pairKernelNorm ν φ κ := by
  simp only [pairKernelNorm, h.smul_eq ha, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem PairProduct.smul (h : PairProduct ν φ κ) (r : ℝ) : PairProduct ν (r • φ) κ := by
  constructor
  · intro L hl i
    rw [h.limit.smul_eq ha]
    obtain ⟨hi, ht⟩ := h.limit L hl i
    simp only [pairObservable_smul, integral_const_mul]
    exact ⟨fun n => (hi n).const_mul r, ht.const_mul r⟩
  · intro i k hk hi
    rw [h.limit.smul_eq ha, pairObservable_smul, integral_const_mul, Pi.smul_apply, smul_eq_mul]
    by_cases hr : r = 0
    · simp [hr]
    rw [pairObservable_smul] at hi
    have hi' : Integrable (pairObservable φ k) ν := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hr, one_mul] using hi.const_mul r⁻¹
    rw [h.ordinary i k hk hi']

omit ha

/-- A product defined simultaneously for all tests on the given interval. -/
structure PairInteraction (ν : Measure (ℝ × (Fin 2 → Cell d)))
    (κ : KernelDistribution d) (t : ℝ) : Prop where
  approximation : SmoothKernelApproximation (regularizedKernel κ) κ
  test : ∀ φ ∈ pairTestSpace d t, PairProduct ν φ κ

noncomputable def PairInteraction.linear (h : PairInteraction ν κ t) :
    pairTestSpace d t →ₗ[ℝ] (Fin d → ℝ) where
  toFun g := pairKernelAction ν g.val κ
  map_add' g f := (h.test _ g.property).limit.add_eq h.approximation (h.test _ f.property).limit
  map_smul' r g := (h.test _ g.property).limit.smul_eq h.approximation r

theorem PairInteraction.congr (h : PairInteraction ν κ t) {g f : pairTestSpace d t}
    (he : Function.uncurry g.val =ᵐ[ν] Function.uncurry f.val) :
    h.linear g = h.linear f := pairKernelAction_congr κ he

end JabinWang
