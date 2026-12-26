import JabinWang.Theorem1Distributional
import JabinWang.DivergenceSize
import JabinWang.HessianSize

/-!
# Theorem 1 using the norms of the data

Use the per-particle entropy of the initial law, the L∞ norm of the
external divergence on the cell and the supremum of the Hessian norms
divided by their exponents. A single auxiliary Sobolev bound suffices
for the construction of representatives and drops out of the estimate.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ}

/-- Theorem 1 for the centered weak formulation of (6) and the
distributional time equation (2) with its spatial products expanded.
The quantitative Hessian supremum is required to be finite. -/
theorem theorem1_torus_pde
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hi : LocallyIntegrable (r 0) volume)
    (g : ℝ → Fin d → Cell d → ℝ) (H : ℝ → Fin (d * d) → Cell d → ℝ)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => H z.1 k z.2)) :
    let W := kernelMatrix hκ hκ'
    let U := kernelVector hκ hκ'
    let P := kernelFields W U g H
    let a := splitSource W U F f r P e σ
    let R := singularReference F f (divergenceSize f) W U r a P e
    let E₀ := normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ 0)
    let A := (hessianSize P t).toReal
    (∃ M, 0 ≤ M ∧ SobolevSlab r P t c M) → hessianSize P t ≠ ∞ →
    ReferenceTimeEquation r (referenceSource κ F f r P e σ) t →
    DistributionalEntropySolution ρ r w e P R σN t →
    Theorem1MaterialConclusion ρ r w e P R κ t σ σN E₀ (divergenceSize f) c
      (referenceSize r P t A) A := by
  intro W U P a R E₀ A hr hH heq hsol
  obtain ⟨M, hM, hr⟩ := hr
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hp : FiniteEntropyDensity m (ρ 0) :=
    ⟨ae_of_all _ (hsol.nonneg 0), hsol.mass 0 (left_mem_Icc.mpr ht.le), hsol.initial⟩
  have h₀ : logPairing m (ρ 0) (ρ 0) ≤ N * E₀ := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    exact le_of_eq (mul_div_cancel₀ _ hn).symm
  exact theorem1_divergence hN ht hσ hσN (hp.normalizedEntropy_nonneg N)
    ENNReal.toReal_nonneg hc hM ENNReal.toReal_nonneg e hκ hκ' hF.distributional h₀ hi
    g H hg hh hr (hessianSlope_of_size (P := P) hh hH) heq hsol

end JabinWang
