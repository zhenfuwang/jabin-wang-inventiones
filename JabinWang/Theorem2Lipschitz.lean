import JabinWang.InviscidLipschitz

/-!
# Theorem 2 with a positive Lipschitz representative

The reference equation is tested against compactly supported smooth
periodic functions. The velocity kernel need only be integrable when
the ordinary particle equation and the spatial moment bounds hold.
For bounded kernels these moment bounds follow from the reference.
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {p : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {c B C A L M σ t : ℝ}

noncomputable def firstOrderConstant (d : ℕ) (c B C M V σ t : ℝ) :=
  horizonConstant (coefficient d M) (d * (C / c)) (max (-Real.log c) (Real.log B)) V σ t

theorem firstOrderConstant_nonneg (d : ℕ) (hc : 0 < c) (hb : c ≤ B)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hσ : 0 ≤ σ) {V : ℝ} (hV : 0 ≤ V) (C : ℝ) :
    0 ≤ firstOrderConstant d c B C M V σ t := by
  have h := coefficient_pos d hM
  have hu := (norm_nonneg _).trans (log_range hc le_rfl hb)
  unfold firstOrderConstant horizonConstant
  positivity

theorem theorem2_lipschitz_functions (e : OrthonormalBasis (Fin d) ℝ E)
    (ht : 0 < t) (hσ : 0 ≤ σ) (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) (hz' : ∀ j, K j 0 = 0)
    (hr : PositiveReference p g c B C) (heq : FunctionFluxEquation K F (Function.curry p) e σ t)
    (hm : MomentPath K D (Function.curry p) (quotientGradient p g) A L M t) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, FunctionEntropySolution ρ w e F f K D τ t →
        LinearEstimate ρ (Function.curry p)
          (firstOrderConstant d c B C M (divergenceSize f) σ t) (A + L) σ τ t := by
  intro N hN τ hτ ρ w hp
  have hi := pairCurrent_of_function e.orthonormal hp.equation hp.toProbabilityData hk.measurable
  exact hr.linear e hN ht hτ hσ hF hk hA hL hM hb hz hz' heq hm (.of_function hp)
    (fun _ => hi.log hr.toRegularDensity hr.positive)

theorem theorem2_lipschitz (e : OrthonormalBasis (Fin d) ℝ E)
    (ht : 0 < t) (hσ : 0 ≤ σ) (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hv : ∀ j x, |K j x| ≤ A)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) (hz' : ∀ j, K j 0 = 0)
    (hr : PositiveReference p g c B C) (heq : FunctionFluxEquation K F (Function.curry p) e σ t) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, Solution ρ w e F f K D τ t →
        LinearEstimate ρ (Function.curry p)
          (firstOrderConstant d c B C (d * (C / c)) (divergenceSize f) σ t) (A + L) σ τ t := by
  intro N hN τ hτ ρ w hp
  have hi := pairCurrent_of_bound hp.toProbabilityData hk.measurable hv
  have hM := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (div_nonneg hr.nonneg hr.positive.le)
  exact hr.linear e hN ht hτ hσ hF hk hA hL hM hb hz hz' heq
    (hr.bounded_moments hA hL hv hb t) hp (fun _ => hi.log hr.toRegularDensity hr.positive)

end JabinWang
