import JabinWang.ShearChaos
import JabinWang.GrowingMarginals

/-!
# Uniform rates with a particle-dependent choice of reference diffusivity
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

variable {m N : ℕ} {T σ c B C : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ} {κ : KernelDistribution (m+1)}
  {p : ∀ N, State N m → ℝ} {ρ : ∀ N, ℝ → State N m → ℝ}
  {w : ∀ N, Fin N → Slab N m → E}
  {r v : ℝ → Cell (m+1) → ℝ} {τ : ℕ → ℝ}

variable {e₀ : OrthonormalBasis (Fin (m+1)) ℝ E}

open Real

variable {θ H : ℝ}

/-- The constant density solves the comparison equation at every
viscosity. Matching its diffusivity to each system removes the mismatch
term without imposing convergence of the diffusivities. -/
theorem Family.rate (h : Family p ρ w e₀ g κ T τ)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hθ : 0 < θ) (hτ : ∀ N, 0 < N → θ ≤ τ N)
    (hH : 0 ≤ H) (hi : ∀ N, 0 < N →
      particleKL (torusVolume (m+1)) (p N) (fun _ => 1) ≤ ENNReal.ofReal (H / N)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N, 0 < N →
      intervalKL (ρ N) (fun _ _ => 1) T ≤ ENNReal.ofReal (D / N) ∧
      (ExchangeableDensity (torusVolume (m+1)) (p N) → ∀ j, 0 < j →
        intervalMarginalError j (ρ N) (fun _ _ => 1) T ≤
          ENNReal.ofReal (√(2 * j * D) / √N)) := by
  let G := FirstOrder.size (fun _ (_ : Cell (m+1)) => 1) T
  let A := FirstOrder.quadraticGrowth κ θ 1 G
  let D := quadraticRateConstant H 0 A ((↑(m+1 : ℕ)) * (G / 1)) θ T
  have hD : 0 ≤ D := quadraticRateConstant_nonneg hH le_rfl
    (FirstOrder.quadraticGrowth_nonneg _ hθ _ _) hθ h.time.le
  refine ⟨D,hD,fun N hN => ?_⟩
  obtain ⟨v,hv,he⟩ := h.uniform (h.positive N hN) hk hd hF
  have hr := hv.rate hN hθ (hτ N hN) hH (le_refl (0:ℝ)) (hi N hN) (by simp)
  obtain ⟨h₁,h₂⟩ := uniform_interval he (ρ N)
  exact ⟨h₁.symm.trans_le hr.1,fun hs j hj => (h₂ j).symm.trans_le (hr.2 hs j hj)⟩

theorem Family.sublinear (h : Family p ρ w e₀ g κ T τ)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hθ : 0 < θ) (hτ : ∀ N, 0 < N → θ ≤ τ N)
    (hH : 0 ≤ H) (hi : ∀ N, 0 < N →
      particleKL (torusVolume (m+1)) (p N) (fun _ => 1) ≤ ENNReal.ofReal (H / N))
    (hs : ∀ᶠ N in atTop, ExchangeableDensity (torusVolume (m+1)) (p N)) :
    Tendsto (fun N => intervalKL (ρ N) (fun _ _ => 1) T) atTop (𝓝 0) ∧
    ∀ j : ℕ → ℕ, (∀ᶠ N in atTop, 0 < j N) →
      Tendsto (fun N => (j N : ℝ) / N) atTop (𝓝 0) →
      Tendsto (fun N => intervalMarginalError (j N) (ρ N) (fun _ _ => 1) T) atTop (𝓝 0) := by
  obtain ⟨D,_,hr⟩ := h.rate hk hd hF hθ hτ hH hi
  constructor
  · have ht : Tendsto (fun N : ℕ => D / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hl := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN using (hr N hN).1
  intro j hj hl
  refine tendsto_of_marginal_rate (C := D) ?_ hl
  filter_upwards [eventually_gt_atTop 0,hs,hj] with N hN he hj' using
    (hr N hN).2 he _ hj'

end

end Shear

end JabinWang
