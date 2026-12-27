import JabinWang.Remark6
import JabinWang.WeakScoreProduct

/-!
# Remark 6 from the weak derivatives of the logarithm

The hypotheses use the weighted moments of the first and second
logarithmic derivatives. No positive lower bound, score supremum or
integrated particle entropy bound enters the assumptions or the rate.
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {A B C G M L σ t : ℝ}

theorem Inviscid.W1Reference.from_log_gradient (hr : W1Reference r t 0 B C)
    (e : OrthonormalBasis (Fin d) ℝ E) (hd : 0 < d) (ht : 0 < t)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (heq : FunctionFluxEquation K F r e σ t)
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogGradientSlice (r q) G) :
    ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G := by
  obtain ⟨J,H,hJ⟩ := hk.normalize hd
  obtain ⟨p,hp⟩ := hr.select ht e.orthonormal hF hJ.kernel (functionFlux_congr heq hJ.agree)
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  filter_upwards [hg,hp.agree,hr.spatial] with q hq ha hw
  exact hq.weighted (hp.cell_lipschitz hC q) ha (fun x => hp.lower (q,x)) hw.periodic

theorem remark6_log (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogGradientSlice (r q) G)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∀ N : ℕ, 0 < N → ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A σ t →
      EqualEstimate ρ r (weightedCoefficient d B G M) (A + L) t :=
  remark6 e hd ht hσ hG hM hF hk hr heq (hr.from_log_gradient e hd ht hF hk heq hg) hs

theorem remark6_bounded_log (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hG : 0 ≤ G)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hv : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A)
    (hr : W1Reference r t 0 B C) (heq : FunctionFluxEquation K F r e σ t)
    (hg : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogGradientSlice (r q) G) :
    ∀ N : ℕ, 0 < N → ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A σ t →
      EqualEstimate ρ r (coefficient d G) (A + L) t :=
  remark6_bounded e hd ht hσ hG hF hk hv hr heq (hr.from_log_gradient e hd ht hF hk heq hg)

end JabinWang
