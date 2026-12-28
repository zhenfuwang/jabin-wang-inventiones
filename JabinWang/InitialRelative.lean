import JabinWang.InitialChaos
import JabinWang.TensorMarginal

/-!
# Corollary 1 from densities of finite relative entropy
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}

theorem ReferenceVersion.finite_iff {a : (Fin N → Cell d) → ℝ}
    (h : ReferenceVersion r v T c) (ht : 0 ≤ T) (hN : 0 < N)
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ a x)
    (hm : (∫ x, a x ∂Measure.pi (fun _ => torusVolume d)) = 1) :
    particleKL (torusVolume d) a (r 0) ≠ ∞ ↔
      absoluteKL (Measure.pi fun _ => torusVolume d) a ≠ ∞ := by
  have h0 := left_mem_Icc.mpr ht
  have he : v 0 =ᵐ[torusVolume d] r 0 := ae_restrict_of_ae h.initial
  obtain ⟨_,hC⟩ := h.logBound
  rw [← particleKL_congr (ae_eq_refl a) he]
  exact particleKL_finite_iff hN hn hm (h.pos h0) (h.density 0 h0).2 (h.measurable h0) (hC 0 h0)

theorem theorem1_family_from_relative_of_multiplier (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → particleKL (torusVolume d) (p N) (r 0) ≠ ∞) :
    ∃ v ρ, InitialFamily p ρ r v e F f κ T σ c τ := by
  obtain ⟨_,hv⟩ := theorem1_quadratic_uniform hT hc e hk hd hF hr (referenceExponent_mem d) heq
  exact theorem1_family_from_initial_of_multiplier hT hσ hc e hk hd hF hb hr heq hτ hn hm fun N hi =>
    (hv.finite_iff hT.le hi (hn N hi) (hm N hi)).mp (h₀ N hi)

theorem theorem1_family_from_relative (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → particleKL (torusVolume d) (p N) (r 0) ≠ ∞) :
    ∃ v ρ, InitialFamily p ρ r v e F f κ T σ c τ :=
  theorem1_family_from_relative_of_multiplier hT hσ hc e hk hd hF
    (FieldMultiplier.of_top e hb) hr heq hτ hn hm h₀

/-- No particle trajectories are assumed. Symmetry is only needed for
the marginal conclusion, and only for sufficiently large particle counts. -/
theorem corollary1_from_initial_of_multiplier (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → particleKL (torusVolume d) (p N) (r 0) ≠ ∞)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (hi : Tendsto (fun N => particleKL (torusVolume d) (p N) (r 0)) atTop (𝓝 0)) :
    ∃ v ρ, InitialFamily p ρ r v e F f κ T σ c τ ∧
      Tendsto (fun N => intervalKL (ρ N) v T) atTop (𝓝 0) ∧
      ((∀ᶠ N in atTop, ExchangeableDensity (torusVolume d) (p N)) →
        ∀ k, 0 < k → Tendsto (fun N => intervalMarginalError k (ρ N) v T) atTop (𝓝 0)) := by
  obtain ⟨v,ρ,h⟩ := theorem1_family_from_relative_of_multiplier hT hσ hc e hk hd hF hb hr heq hτ hn hm h₀
  exact ⟨v,ρ,h,h.entropy_tendsto hlim hi,h.chaos hlim hi⟩

theorem corollary1_from_initial (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → particleKL (torusVolume d) (p N) (r 0) ≠ ∞)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (hi : Tendsto (fun N => particleKL (torusVolume d) (p N) (r 0)) atTop (𝓝 0)) :
    ∃ v ρ, InitialFamily p ρ r v e F f κ T σ c τ ∧
      Tendsto (fun N => intervalKL (ρ N) v T) atTop (𝓝 0) ∧
      ((∀ᶠ N in atTop, ExchangeableDensity (torusVolume d) (p N)) →
        ∀ k, 0 < k → Tendsto (fun N => intervalMarginalError k (ρ N) v T) atTop (𝓝 0)) :=
  corollary1_from_initial_of_multiplier hT hσ hc e hk hd hF
    (FieldMultiplier.of_top e hb) hr heq hτ hn hm h₀ hlim hi

theorem ReferenceVersion.initial_product (h : ReferenceVersion r v T c) (ht : 0 ≤ T) (N : ℕ) :
    (∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ productDensity N (r 0) x) ∧
    (∫ x, productDensity N (r 0) x ∂Measure.pi (fun _ => torusVolume d)) = 1 ∧
    particleKL (torusVolume d) (productDensity N (r 0)) (r 0) = 0 := by
  have h0 := left_mem_Icc.mpr ht
  have he : v 0 =ᵐ[torusVolume d] r 0 := ae_restrict_of_ae h.initial
  have hm := (integral_congr_ae he.symm).trans (h.density 0 h0).2
  have hn : ∀ᵐ x ∂torusVolume d, 0 ≤ r 0 x := he.mono fun x hx => (h.pos h0 x).le.trans_eq hx
  have hx (i : Fin N) : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => torusVolume d), 0 ≤ r 0 (x i) :=
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae hn
  have hp : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ productDensity N (r 0) x :=
    (ae_all_iff.mpr hx).mono fun _ h' => Finset.prod_nonneg fun i _ => h' i
  exact ⟨hp,integral_productDensity _ hm,
    (particleKL_eq_zero_iff hp (integral_productDensity _ hm) hn hm).mpr (ae_eq_refl _)⟩

end JabinWang
