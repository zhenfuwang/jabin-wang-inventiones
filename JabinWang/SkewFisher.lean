import JabinWang.SkewParticle
import JabinWang.ParticleSelection
import JabinWang.PrefixBalance

/-!
# Recovering the full Fisher integral from almost-everywhere dissipation
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

/-- Local data selected before imposing any reference equation. -/
structure Prepared (A : Potential d) (ρ : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (τ T : ℝ) : Prop where
  solution : Solution A ρ w e F f κ τ T
  initial : absoluteKL (base N d) (ρ 0) ≠ ∞
  testing : ParticleTestingData ρ w e F T
  uniform : UniformParticleEntropy ρ T
  fisher : FisherData ρ w T

theorem Prepared.gradients (h : Prepared A ρ w e F f κ τ T) (hs : s ≤ T) :
    GradientSlab ρ w e s :=
  ⟨probability_prefix h.solution.toProbabilityData hs,h.fisher.restrict hs,
    ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hs) h.testing.gradient⟩

theorem Solution.finite (h : Solution A ρ w e F f κ τ T) (hτ : 0 < τ)
    (h₀ : absoluteKL (base N d) (ρ 0) ≠ ∞) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      Integrable (fun x => ρ s x * Real.log (ρ s x)) (base N d) ∧
      FisherData ρ w s ∧ KernelDissipation ρ w f κ τ s := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,h.probability,h.measurableGradient,
    h.dissipation] with s hs hp hw hd
  exact (extendedDissipation_iff hτ h.toProbabilityData h₀ hs.2 hp.1 hp.2 hw).mp hd

theorem Solution.prepare (h : Solution A ρ w e F f κ τ T) (hT : 0 < T) (hτ : 0 < τ)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (h₀ : absoluteKL (base N d) (ρ 0) ≠ ∞)
    (hn : ∀ s x, 0 ≤ ρ s x)
    (hm : ∀ s ∈ Icc 0 T, (∫ x, ρ s x ∂base N d) = 1) :
    Prepared A ρ w e F f κ τ T := by
  have hu := h.finite hτ h₀
  have hf := hu.mono fun _ hs => hs.2.1
  have ht : ParticleTestingData ρ w e F T :=
    ⟨h.measurable,hn,hm,h.gradient.slices h.measurable hn hm he hf,hf,
      h.equation.current h.measurable hn hm⟩
  let L := logPairing (base N d) (ρ 0) (ρ 0) + N * T * productionRate κ f τ
  have hb : ∀ᵐ s ∂volume.restrict (Icc 0 T), logPairing (base N d) (ρ s) (ρ s) +
      τ / 2 * scoreEnergy (particleLaw (base N d) ρ s) (densityScore ρ w) ≤ L := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hu] with s hs hx
    exact (ht.production hs hτ le_rfl he hk hd hF hx.2.1 hx.2.2).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg N)) (productionRate_nonneg κ f hτ)))
  refine ⟨h,h₀,ht,⟨L,?_⟩,h.toProbabilityData.fisher_closed hT (C := L / (τ / 2)) ?_⟩
  · filter_upwards [hu,hb] with s hs ha
    exact ⟨hs.1,(le_add_of_nonneg_right
      (mul_nonneg (half_pos hτ).le (scoreEnergy_nonneg _ _))).trans ha⟩
  filter_upwards [hf,hb,ae_restrict_mem measurableSet_Icc] with s hs ha hst
  refine ⟨hs,?_⟩
  rw [hs.totalFisher_toReal h.measurable (h.toProbabilityData.nonneg_prefix hst.2),
    ← scoreEnergy_densityScore h.measurable hn,le_div_iff₀ (half_pos hτ)]
  have hp : 0 ≤ logPairing (base N d) (ρ s) (ρ s) :=
    ENNReal.toReal_nonneg.trans_eq (absoluteKL_formula (ae_of_all _ (hn s)) (hm s hst)).2
  change scoreEnergy (particleLaw (base N d) ρ s) (densityScore ρ w) * _ ≤ _
  linarith only [hp,ha]

end Skew

end

end JabinWang
