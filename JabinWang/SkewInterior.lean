import JabinWang.SkewRate

/-!
# From compact configuration tests to weak balances on open time intervals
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

set_option maxHeartbeats 500000 in
theorem product_balance (A : Potential d) (h : ParticleTestingData ρ w e F T)
    (hg : GradientSlab ρ w e T)
    (ht : 0 < T) (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hF : StronglyMeasurable F) (hk : KernelSplit κ W U K)
    (hφ : MovingConfiguration φ) (hη : EarlyTest T η) :
    let m := base N d
    let μ := particleLaw m ρ T
    let ψ := fun z => φ z * η z.1
    let p := fun s => ∫ x, ρ s x * φ (s, x) ∂m
    (∫ z, regularParticleTest e F τ ψ z ∂μ) + particleInteraction μ κ e ψ + current A w e ψ T +
      (∫ x, ρ 0 x * ψ (0, x) ∂m) = 0 ↔
      (∫ s in (0 : ℝ)..T, (p s - p 0) * deriv η s) =
        -(∫ s in (0 : ℝ)..T, rate A ρ w e F κ τ φ s * η s) := by
  intro m μ ψ p
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg h.mass
  have hp : IntervalIntegrable p volume 0 T :=
    (particleLaw_integral ht.le h.measurable h.nonneg
      (continuous_particle_integrable hφ.smooth.continuous)).2
  have hd := hη.smooth.continuous_deriv (by simp)
  have hd' := hd.intervalIntegrable (μ := volume) 0 T
  have hpd := hp.mul_continuousOn hd.continuousOn
  obtain ⟨hi,hr⟩ := rate_integral A h hg ht he hn hF hk (hφ.mul_time hη.smooth)
    (hη.product φ) τ
  let g := rate A ρ w e F κ τ φ
  have hg : (fun s => rate A ρ w e F κ τ ψ s) =ᵐ[volume.restrict (Set.uIoc 0 T)]
      fun s => p s * deriv η s + g s * η s := by
    rw [Set.uIoc_of_le ht.le, restrict_Ioc_eq_restrict_Icc]
    exact particleRate_mul A h he hk hφ hη τ
  have hgi : IntervalIntegrable (fun s => g s * η s) volume 0 T := by
    refine (hi.sub hpd).congr_ae ?_
    filter_upwards [hg] with s hs
    exact sub_eq_of_eq_add' hs
  have h0 : (∫ x, ρ 0 x * ψ (0, x) ∂m) = p 0 * η 0 := by
    simp only [ψ, p, ← mul_assoc, integral_mul_const]
  erw [hr, intervalIntegral.integral_congr_ae_restrict hg,
    intervalIntegral.integral_add hpd hgi, h0]
  simp only [sub_mul]
  erw [intervalIntegral.integral_sub hpd (hd'.const_mul (p 0)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.smooth.differentiable (by simp) x) hd',
    hη.terminal]
  unfold g
  constructor <;> intro hh <;> linarith only [hh]

/-- With the particle testing data, the two presentations of the
distributional equation are equivalent. The individual pair limits
follow from the same data. -/
theorem equation_iff (A : Potential d) (h : ParticleTestingData ρ w e F T)
    (hg : GradientSlab ρ w e T)
    (ht : 0 < T) (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hF : StronglyMeasurable F) (hk : KernelSplit κ W U K) :
    ParticleEquation A ρ w e F κ τ T ↔ InteriorEquation A ρ w e F κ τ T := by
  constructor
  · intro hc ψ hψ η hη
    exact (product_balance A h hg ht he hn hF hk hψ hη).mp
      (hc _ (hψ.mul_time hη.smooth) (hη.product ψ)).2.2
  · intro hi ψ hψ hc
    refine ⟨(h.rate ht he hn hF hk hψ hc).1,entry_integrable A hg hψ,?_⟩
    obtain ⟨χ, hχ, heq⟩ := hc.cutoff ht
    have hb := (product_balance (τ := τ) A h hg ht he hn hF hk hψ hχ).mpr (hi ψ hψ χ hχ)
    dsimp only at hb
    have h0 (x) : ψ (0, x) * χ 0 = ψ (0, x) := congrFun heq (0, x)
    simpa only [heq, h0] using hb

theorem Prepared.interior (h : Prepared A ρ w e F f κ τ T) (hT : 0 < T)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v,e j⟫|)
    (hF : StronglyMeasurable F) (hk : KernelSplit κ W U K) :
    InteriorEquation A ρ w e F κ τ T :=
  (equation_iff A h.testing (h.gradients le_rfl) hT he hn hF hk).mp h.solution.equation

end Skew

end

end JabinWang
