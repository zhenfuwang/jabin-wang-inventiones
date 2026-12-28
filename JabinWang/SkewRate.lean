import JabinWang.SkewFisher

/-!
# The time rate of a moving configuration test with skew transport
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

def rate (A : Potential d) (ρ : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E)
    (e : Fin d → E) (F : Cell d → E) (κ : KernelDistribution d) (τ : ℝ)
    (φ : SpaceTime N d → ℝ) (s : ℝ) :=
  particleRate ρ e F κ τ φ s + currentRate A w e φ s

def observation (ρ : ℝ → Config N d → ℝ) (φ : SpaceTime N d → ℝ) (s : ℝ) :=
  ∫ x, ρ s x * φ (s,x) ∂base N d

def InteriorEquation (A : Potential d) (ρ : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E) (F : Cell d → E)
    (κ : KernelDistribution d) (τ T : ℝ) :=
  ∀ φ, MovingConfiguration φ → InteriorBalance (observation ρ φ) (rate A ρ w e F κ τ φ) T

theorem particleRate_mul (A : Potential d) (h : ParticleTestingData ρ w e F T)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hφ : MovingConfiguration φ) (hη : EarlyTest T η) (τ : ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      rate A ρ w e F κ τ (fun z => φ z * η z.1) s =
        observation ρ φ s * deriv η s + rate A ρ w e F κ τ φ s * η s := by
  filter_upwards [h.rate_mul (σN := τ) he hk hφ hη.smooth] with s hs
  rw [rate,rate,currentRate_mul A w e hφ,hs,add_mul,add_assoc]
  rfl

theorem rate_integral (A : Potential d) (h : ParticleTestingData ρ w e F T)
    (hg : GradientSlab ρ w e T) (hT : 0 < T)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v,e j⟫|)
    (hF : StronglyMeasurable F) (hk : KernelSplit κ W U K)
    (hφ : MovingConfiguration φ) (hc : CompactTime T φ) (τ : ℝ) :
    let μ := particleLaw (base N d) ρ T
    IntervalIntegrable (rate A ρ w e F κ τ φ) volume 0 T ∧
      (∫ z, regularParticleTest e F τ φ z ∂μ) + particleInteraction μ κ e φ +
        current A w e φ T = ∫ s in (0 : ℝ)..T, rate A ρ w e F κ τ φ s := by
  intro μ
  obtain ⟨_,hi,hr⟩ := h.rate (σN := τ) hT he hn hF hk hφ hc
  obtain ⟨hj,hu⟩ := current_integral A hg hT.le hφ
  refine ⟨hi.add hj,?_⟩
  exact (congrArg₂ (· + ·) hr hu).trans (intervalIntegral.integral_add hi hj).symm

theorem observation_integrable (h : ParticleTestingData ρ w e F T)
    (hs : s ∈ Icc 0 T) (hφ : MovingConfiguration φ) :
    IntervalIntegrable (observation ρ φ) volume 0 s := by
  haveI := particleLaw_finite h.measurable h.nonneg
    (fun u hu => h.mass u (Set.Icc_subset_Icc_right hs.2 hu))
  exact (particleLaw_integral (m := base N d) hs.1 h.measurable h.nonneg
    (continuous_particle_integrable hφ.smooth.continuous)).2

theorem rate_on (A : Potential d) (h : ParticleTestingData ρ w e F T)
    (hs : s ∈ Icc 0 T) (hg : GradientSlab ρ w e s) (he : Orthonormal ℝ e)
    (hk : KernelSplit κ W U K) (hF : ParticleCurrent ρ F s)
    (hφ : MovingConfiguration φ) (τ : ℝ) :
    IntervalIntegrable (rate A ρ w e F κ τ φ) volume 0 s :=
  ((h.rate_at (σN := τ) hs hg.fisher he hk hF hφ).2.2.2.1).add
    (current_integral A hg hs.1 hφ).1

end Skew

end

end JabinWang
