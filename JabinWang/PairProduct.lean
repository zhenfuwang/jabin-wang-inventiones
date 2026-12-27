import JabinWang.PairKernel
import JabinWang.PairDisplacement
import JabinWang.IntegrableKernel

/-!
# Size and interpretation of the pair product

The Euclidean estimate follows from testing by all unit vectors.
Whenever the ordinary product with a function kernel is integrable,
the same pairing is its Lebesgue integral.
-/

namespace JabinWang
open MeasureTheory Finset Filter

variable {N d : ℕ} {ν : Measure (ℝ × (Fin 2 → Cell d))}
  {φ : ℝ → (Fin 2 → Cell d) → ℝ} {κ : KernelDistribution d}

theorem sqrt_sum_sq_of_contractions {v : Fin d → ℝ} {C : ℝ}
    (h : ∀ u : Fin d → ℝ, ∑ i, u i ^ 2 ≤ 1 → |∑ i, u i * v i| ≤ C) :
    Real.sqrt (∑ i, v i ^ 2) ≤ C := by
  let r := Real.sqrt (∑ i, v i ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr.eq_or_lt with he | hp
  · exact he.symm.trans_le ((abs_nonneg _).trans (h (fun _ => 0) (by simp)))
  have h2 : ∑ i, v i ^ 2 = r ^ 2 :=
    (Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (v i))).symm
  have hu : ∑ i, (v i / r) ^ 2 ≤ 1 := by
    simp only [div_pow, ← sum_div, h2, div_self (pow_ne_zero 2 hp.ne')]
    exact le_rfl
  refine le_trans ?_ (h (fun i => v i / r) hu)
  change r ≤ |∑ i, v i / r * v i|
  simp only [div_mul_eq_mul_div, ← pow_two, ← sum_div, h2]
  rw [sq, mul_div_cancel_right₀ _ hp.ne', abs_of_pos hp]

/-- Euclidean length of the vector-valued integral in (10). -/
noncomputable def pairKernelNorm (ν : Measure (ℝ × (Fin 2 → Cell d)))
    (φ : ℝ → (Fin 2 → Cell d) → ℝ) (κ : KernelDistribution d) : ℝ :=
  Real.sqrt (∑ i, pairKernelAction ν φ κ i ^ 2)

structure PairProduct (ν : Measure (ℝ × (Fin 2 → Cell d)))
    (φ : ℝ → (Fin 2 → Cell d) → ℝ) (κ : KernelDistribution d) : Prop where
  limit : PairKernelLimit ν φ κ
  ordinary : ∀ i k, KernelDensity κ i k → Integrable (pairObservable φ k) ν →
    pairKernelAction ν φ κ i = ∫ y, pairObservable φ k y ∂ν

theorem DisplacementTest.pair_product {μ : Measure (ℝ × (Fin N → Cell d))}
    {a : Fin 2 ↪ Fin N} {H : Fin d → ℝ × (Fin N → Cell d) → ℝ}
    {p : Cell d → ℝ} {G : Fin d → Cell d → ℝ}
    (h : DisplacementTest μ (fun z => z.2 (a 0) - z.2 (a 1)) (pairPull a φ) H p G)
    (hφ : Measurable (Function.uncurry φ)) (hν : MeasurePreserving (projectLabels a) μ ν)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    PairProduct ν φ κ ∧ pairKernelAction ν φ κ = fun i => sobolevAction κ i p := by
  obtain ⟨hl, he⟩ := h.pair_limit hφ hν hk hd
  refine ⟨⟨hl, ?_⟩, he⟩
  intro i k hk' hi
  have hw (j) := (h.weak j).weak_L1 h.periodic h.integrable (h.periodic_grad j) (h.integrable_grad j)
  obtain ⟨hint, heval⟩ := h.density.eval hk'.measurable hk'.periodic
    (hν.integrable_comp_of_integrable hi)
  rw [he, ← integral_preserving hν (measurable_pairObservable hφ hk'.measurable)]
  exact (hk'.tendsto_action hk h.periodic h.integrable h.local_grad hw hint).limUnder_eq.trans heval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {s t : ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ} {M : ℝ → ℝ}

/-- The bound with the Fisher information of one label needs no exchangeability. -/
theorem ParticleTestingData.pair_product (h : ParticleTestingData ρ w e F t)
    (he : Orthonormal ℝ e) (hs : s ∈ Set.Icc 0 t) (hf : FisherData ρ w s)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hφ : PairSobolev φ D M t) (a : Fin 2 ↪ Fin N) (hν :
      MeasurePreserving (projectLabels a) (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) ν) :
    PairProduct ν φ κ ∧
    pairKernelNorm ν φ κ ≤ frobeniusNegativeNorm κ *
      (1 + s + ∫ z, ‖densityScore ρ w (a 0) z‖ ^ 2
        ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s) := by
  obtain ⟨H, p, G, L, hp, hi, hl, hb⟩ := h.pair_displacement he hs hf hφ a
  obtain ⟨ht, heq⟩ := hp.pair_product hφ.measurable hν hk hd
  refine ⟨ht, ?_⟩
  rw [pairKernelNorm, heq]
  exact sqrt_sum_sq_of_contractions fun _ hu => (hp.contraction hk hu hi hl).trans
    (mul_le_mul_of_nonneg_left hb (frobeniusNegativeNorm_nonneg _))

end JabinWang
