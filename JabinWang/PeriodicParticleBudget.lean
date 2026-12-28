import JabinWang.PeriodicDirectionalCost
import JabinWang.Theorem1MarginalFisher
import JabinWang.PrefixEquation

/-!
# From the entropy inequality in Definition 2 to the directional estimates
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

/-- Identification of the two divergence actions in (8) on a prefix. -/
def DivergenceWork (ρ : ℝ → Config N d → ℝ) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (b : Axis N d → Config N d → ℝ) (t : ℝ) : Prop :=
  let m := particleLaw (base N d) ρ t
  (∫ s in (0:ℝ)..t, work (ρ s) b) =
    (∫ z, liftSum N (fun _ => f) z ∂m) + kernelParticleDivergence m κ

variable (e₀ : OrthonormalBasis (Fin d) ℝ E)
  (h : ClosedEntropySolution ρ w e₀ F f κ σ T)
  (h₀ : absoluteKL (base N d) (ρ 0) ≠ ∞) (ht : t ∈ Icc 0 T)
include h h₀ ht

theorem gradient_prefix : GradientSlab ρ w e₀ t :=
  (GradientSlab.of_distribution e₀ h.toProbabilityData
    (h.finiteAt h₀ T (right_mem_Icc.mpr (ht.1.trans ht.2))).fisher h.gradient).restrict ht.2

/-- The weak gradient in (8) provides the directional bounds on the
entire prefix, with no continuity requirement at its endpoint. -/
theorem particle_budget (hc : LocalTrace ρ t) :
    Budget ρ (axisCost ρ w e₀) t := by
  have hg := gradient_prefix e₀ h h₀ ht
  exact ⟨fun s _ => h.nonneg s,fun s hs => h.mass s (Icc_subset_Icc_right ht.2 hs),
    hc,fun _ _ => h.measurable.of_uncurry_left,(h.finiteAt h₀ t ht).entropy,
    axis_bound hg e₀.orthonormal,axis_interval hg e₀.orthonormal ht.1⟩

theorem production_eq (hw : DivergenceWork ρ f κ b t) :
    let m := particleLaw (base N d) ρ t
    production ρ b σ t (axisCost ρ w e₀) =
      logPairing (base N d) (ρ t) (ρ t) +
      σ * (∑ i, ∫ z, ‖w i z‖^2 / ρ z.1 z.2 ∂configurationMeasure (torusVolume d) N t) +
      ((∫ z, liftSum N (fun _ => f) z ∂m) + kernelParticleDivergence m κ) := by
  intro m
  rw [production,axis_total e₀ (gradient_prefix e₀ h h₀ ht) ht.1,
    entropyIntegral_eq (h.mass _ ht) (h.finiteAt h₀ t ht).entropy,hw]

theorem particle_production (hw : DivergenceWork ρ f κ b t) :
    production ρ b σ t (axisCost ρ w e₀) ≤ entropyIntegral (ρ 0) := by
  have hs := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hu := (h.finiteAt h₀ t ht).dissipation
  have hv := production_eq e₀ h h₀ ht hw
  unfold KernelDissipation at hu
  rw [entropyIntegral_eq (h.mass 0 hs) (h.finiteAt h₀ 0 hs).entropy]
  dsimp only [base,configurationMeasure] at hu hv ⊢
  linarith only [hu,hv]

end PeriodicFlow

end JabinWang
