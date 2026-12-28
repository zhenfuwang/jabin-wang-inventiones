import JabinWang.PairAverage

/-!
# Estimate (10) on the two-particle marginal

Exchangeability almost everywhere in time suffices. It makes the
averaged estimate apply to any prescribed pair, even when the input
density is changed arbitrarily at exceptional positive times.
-/

namespace JabinWang
open MeasureTheory Set Finset
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {φ : ℝ → (Fin 2 → Cell d) → ℝ} {D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ}
  {M : ℝ → ℝ} {s t σ σN : ℝ}

/-- Exchangeability turns a bound averaged over first labels into a
bound on any given ordered pair. No equation for the law is needed. -/
theorem ExchangeableOn.pair_of_average {R : ℝ} (hex : ExchangeableOn ρ t)
    (hρ : ProbabilityData ρ t) (hs : s ∈ Icc 0 t) (hr : 0 ≤ R)
    (hA : ∀ A : Fin N → (Fin 2 ↪ Fin N), (∀ i, A i 0 = i) →
      (∑ i, pairKernelNorm (marginalLaw ρ s (A i)) φ κ) / N ≤ frobeniusNegativeNorm κ * R)
    (a : Fin 2 ↪ Fin N) :
    let ν := marginalLaw ρ s a
    pairKernelNorm ν φ κ ≤ frobeniusNegativeNorm κ * R ∧
      1 / frobeniusNegativeNorm κ * pairKernelNorm ν φ κ ≤ R := by
  intro ν
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos (a 0))
  let A := fun i => a.trans (Equiv.swap (a 0) i).toEmbedding
  have hfirst (i) : A i 0 = i := Equiv.swap_apply_left _ _
  have he (i) : marginalLaw ρ s (A i) = ν :=
    hex.marginalLaw_permute hρ hs.2 a (Equiv.swap (a 0) i)
  have hb : pairKernelNorm ν φ κ ≤ frobeniusNegativeNorm κ * R := by
    have hsum := hA A hfirst
    simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn.ne'] at hsum
    exact hsum
  refine ⟨hb, ?_⟩
  rcases (frobeniusNegativeNorm_nonneg κ).eq_or_lt with hz | hk'
  · rw [← hz, div_zero, zero_mul]
    exact hr
  · rw [one_div, inv_mul_le_iff₀ hk']
    exact hb

/-- The integral is a limit of ordinary integrals on the original
marginal law. The undivided estimate also forces it to vanish for
a kernel with zero negative norm. -/
theorem proposition1_ten (ht : 0 < t) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EntropySolution ρ e F f κ σN t) (hex : ExchangeableOn ρ t)
    (hφ : PairSobolev φ D M t) (hs : s ∈ Icc 0 t) (a : Fin 2 ↪ Fin N) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    let R := 1 + s + (2 / (N * σ) * (∫ x, ρ 0 x * Real.log (ρ 0 x) ∂m) +
      s * frobeniusNegativeNorm (kernelDiv κ) ^ 2 / σ ^ 2 + s * (2 * divergenceSize f / σ))
    let ν := marginalLaw ρ s a
    PairProduct ν φ κ ∧ pairKernelNorm ν φ κ ≤ frobeniusNegativeNorm κ * R ∧
      1 / frobeniusNegativeNorm κ * pairKernelNorm ν φ κ ≤ R := by
  intro m R ν
  have hN : 0 < N := Fin.pos (a 0)
  obtain ⟨hr, hp, hA⟩ := proposition1_ten_average hN ht hσ hle e hk hd hF h0 h hφ hs
  exact ⟨hp a,hex.pair_of_average h.choose_spec.toProbabilityData hs hr hA a⟩

end JabinWang
