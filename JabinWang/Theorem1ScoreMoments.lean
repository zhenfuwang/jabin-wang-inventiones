import JabinWang.MomentReference
import JabinWang.Theorem1SplitW1KL
import JabinWang.ShiftedKLRate

/-!
# Theorem 1 with a coefficient determined by weighted score and Hessian moments
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {c B C A L G M σ τ T : ℝ}
  {e : Fin d → E}

open scoped ENNReal
open FirstOrder

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {κ : KernelDistribution d} {β : ℝ}

theorem theorem1_split_w1_rate (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    ShiftedKL ρ r e F f κ σ τ T c
      (fun β => w1Rate d σ τ β (initialBoltzmann ρ / N)
        (divergenceSize f) (Real.sqrt d * C / c)) := by
  refine (theorem1_split_w1_closed hN hT hτ e hk hd hF hc hr heq hsol).mono fun β hβ _ => ?_
  exact w1Rate_mono d σ τ _ _ hβ (div_nonneg ENNReal.toReal_nonneg hc.le)
    (div_le_div_of_nonneg_right hr.gradient_bound hc.le)

/-- The two moment assumptions replace explicit lower and upper bounds and
the Sobolev regularity hypothesis on the reference density. The general
negative Sobolev assumptions on K and its divergence are unchanged.
The same traces work for every diffusion floor. -/
theorem theorem1_moments (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : MomentReference r T G M) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    ShiftedKL ρ r e F f κ σ τ T (densityFloor d G)
      (fun β => w1Rate d σ τ β (initialBoltzmann ρ / N) (divergenceSize f)
        (Real.sqrt d * momentDerivative d G M / densityFloor d G)) :=
  theorem1_split_w1_rate hN hT hτ e hk hd hF (densityFloor_pos _ _) hr.first_order heq hsol

theorem theorem1_moments_matched (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : MomentReference r T G M) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ σ T) :
    ShiftedKL ρ r e F f κ σ σ T (densityFloor d G)
      (fun β => w1InteractionRate d β (Real.sqrt d * momentDerivative d G M / densityFloor d G)) := by
  simpa only [w1Rate,if_true] using theorem1_moments hN hT hσ e hk hd hF hr heq hsol
end JabinWang
