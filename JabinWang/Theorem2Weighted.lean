import JabinWang.Theorem2Quadratic

/-!
# Theorem 2 with a weighted score and no separate log bound

The regularized floor estimate permits a first-order reference with
a zero initial lower bound in the assumptions. The exponential rate
before converting the viscosity error to a linear one is independent
of the time horizon and of the Lipschitz constant of the density.
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {A B C G M L σ t : ℝ}

noncomputable def weightedCoefficient (d : ℕ) (B G M : ℝ) :=
  max (coefficient d G) (coefficient d (slopeConstant d (densityFloor d G) B M))

theorem weightedCoefficient_pos (d : ℕ) (B M : ℝ) (hG : 0 ≤ G) :
    0 < weightedCoefficient d B G M :=
  (coefficient_pos d hG).trans_le (le_max_left _ _)

theorem theorem2_quadratic (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∀ N : ℕ, 0 < N → ∀ τ, 0 ≤ τ → (τ = 0 → σ = 0) →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        Estimate ρ r (weightedCoefficient d B G M) (A + L) σ τ
          (d * (d * C / densityFloor d G)) t := by
  have hu := hr.weighted e hd ht hG hF hk heq hg
  have hc := densityFloor_pos d G
  have hR := add_nonneg hk.nonneg hk.div_nonneg
  intro N hN τ hτ hσ ρ w hw
  rcases hk.velocity with hv | ho
  · exact (theorem2_bounded_quadratic e hd ht hc hG hF hk hv hu heq hg N hN τ hτ hσ ρ w hw).mono
      hR (le_max_left _ _)
  exact (theorem2_odd_quadratic e ht hc hM hF hk ho hu heq hs N hN τ hτ hσ ρ w hw).mono
    hR (le_max_right _ _)

theorem theorem2_weighted (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∀ N : ℕ, 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        LinearEstimate ρ r (comparisonConstant d (densityFloor d G) B C M
          (divergenceSize f) σ t) (A + L) σ τ t :=
  theorem2_hessian e hd ht hσ (densityFloor_pos d G) hM hF hk
    (hr.weighted e hd ht hG hF hk heq hg) heq hs

end JabinWang
