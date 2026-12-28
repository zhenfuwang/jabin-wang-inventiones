import JabinWang.PeriodicVisibleDrift
import JabinWang.PeriodicEntropyContraction

/-!
# Smooth representative drift for testing a particle equation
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

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

/-- The smooth drift has the same divergence actions as the given
field and interaction. Agreement of the velocities themselves is only
required in the directions used to test the equation. -/
structure DriftModel (f : Cell d → ℝ) (κ : KernelDistribution d)
    (H K : Fin d → Cell d → ℝ) : Prop where
  external : ∀ j, PeriodicTest (H j)
  interaction : ∀ j, PeriodicTest (K j)
  field_div : f =ᵐ[torusVolume d] classicalDivergence H
  kernel_div : ∀ ψ, PeriodicTest ψ → kernelDiv κ () ψ =
    ∫ x, classicalDivergence K x * ψ x ∂torusVolume d

theorem DriftModel.smooth (hH : ∀ j, PeriodicTest (H j)) (hK : ∀ j, PeriodicTest (K j)) :
    DriftModel (classicalDivergence H) (functionKernel K) H K :=
  ⟨hH,hK,ae_eq_refl _,(integrableKernel_of_smooth hK).divergence.action⟩

theorem DriftModel.add (h : DriftModel f κ H K) (hs : DivergenceFreeKernel τ) :
    DriftModel f (κ+τ) H K :=
  ⟨h.external,h.interaction,h.field_div,fun ψ hp => (hs.div_add κ hp).trans (h.kernel_div ψ hp)⟩

theorem DriftModel.test (h : DriftModel f κ H K) (a : Axis N d) :
    JointPeriodicTest (smoothDrift H K a) := smoothDrift_test h.external h.interaction a

theorem DriftModel.work (h : DriftModel f κ H K) (ht : t ∈ Icc 0 T)
    (hp : ClosedEntropySolution ρ w e F f κ σ T) :
    DivergenceWork ρ f κ (smoothDrift H K) t := by
  haveI := particleLaw_finite hp.measurable hp.nonneg
    (fun s hs => hp.mass s (Icc_subset_Icc_right ht.2 hs))
  exact divergence_work ht.1 hp.measurable hp.nonneg h.external h.interaction h.field_div
    h.kernel_div

/-- The data obtained by restricting a particle solution to one prefix.
Both the test family and the entropy inequality refer to the same drift. -/
structure ProjectedLaw (ρ : ℝ → Config N d → ℝ) (w : Fin N → SpaceTime N d → E)
    (e : Fin d → E) (F : Cell d → E) (κ : KernelDistribution d)
    (H K : Fin d → Cell d → ℝ) (σ T : ℝ) : Prop extends Budget ρ (axisCost ρ w e) T where
  inequality : production ρ (smoothDrift H K) σ T (axisCost ρ w e) ≤ entropyIntegral (ρ 0)
  balance : ∀ φ, JointPeriodicTest φ → Visible e F κ H K φ →
    BalanceOn ρ (smoothDrift H K) σ T φ

theorem ProjectedLaw.equation (h : ProjectedLaw ρ w e F κ H K σ T)
    (hm : DriftModel f κ H K) (hc : ∀ j, Component e F κ H K j) :
    Equation ρ (smoothDrift H K) σ T :=
  h.toBudget.equation hm.test fun φ hf => h.balance φ hf (fun j => Or.inr (hc j))

theorem DriftModel.projected (h : DriftModel f κ H K)
    (e₀ : OrthonormalBasis (Fin d) ℝ E) (ht : t ∈ Icc 0 T)
    (hp : ClosedEntropySolution ρ w e₀ F f κ σ T)
    (h₀ : absoluteKL (base N d) (ρ 0) ≠ ∞) (hc : JointTraceContinuous ρ t)
    (heq : ∀ s ∈ Icc 0 t, ParticleEquationAt ρ ρ e₀ F κ σ s) :
    ProjectedLaw ρ w e₀ F κ H K σ t :=
  ⟨particle_budget e₀ hp h₀ ht (local_of_joint hc),particle_production e₀ hp h₀ ht (h.work ht hp),
    fun _ hf hv => hv.balance e₀.orthonormal h.external h.interaction hf hp.measurable hp.nonneg
      (fun s hs => hp.mass s (Icc_subset_Icc_right ht.2 hs)) heq⟩

end PeriodicFlow

end JabinWang
