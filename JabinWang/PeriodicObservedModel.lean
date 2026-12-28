import JabinWang.PeriodicResolvedTraces
import JabinWang.PeriodicSelection
import JabinWang.EntropyDefect

/-!
# Entropy equality and strong time traces for projected particle dynamics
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

variable {μ ν : ℝ → Config N d → ℝ} {v : Fin N → SpaceTime N d → E}
  {G : Cell d → E} {f' : Cell d → ℝ} {θ : ℝ}

variable {A : (Config N d → ℝ) → Prop} {ξ : ℝ → Config N d → ℝ}

/-- A test class resolving the smooth drift and avoiding all directions
in which the original velocities may differ from that drift. -/
structure ObservedModel (A : (Config N d → ℝ) → Prop) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (H K : Fin d → Cell d → ℝ) : Prop extends DriftModel f κ H K where
  resolves : Resolving A (smoothDrift H K)
  visible : ∀ φ, JointPeriodicTest φ → A φ → Visible e F κ H K φ

theorem DriftModel.full (h : DriftModel f κ H K) (hc : ∀ j, Component e F κ H K j) :
    ObservedModel (N := N) (fun _ => True) e F f κ H K :=
  ⟨h,resolving_all h.test,fun _ _ _ j => Or.inr (hc j)⟩

theorem Selected.resolved (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (h : Selected ρ w e₀ F f κ σ T) (ht : 0 ≤ T) (hσ : 0 ≤ σ)
    (hm : ObservedModel A e₀ F f κ H K) (h₀ : DeterminesEntropy A (ρ 0)) :
    ResolvedPath A ρ (axisCost ρ w e₀) (smoothDrift H K) σ T := by
  have hp {s} (hs : s ∈ Icc 0 T) := h.projected e₀ hm.toDriftModel hs
  exact ⟨ht,hm.test,hσ,hm.resolves,fun _ hs => (hp hs).toBudget,
    fun φ hf hφ => (hp (right_mem_Icc.mpr ht)).balance φ hf (hm.visible φ hf hφ),
    fun _ hs => (hp hs).inequality,h₀⟩

theorem Selected.defect_formula (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (h : Selected ρ w e₀ F f κ σ T) (hm : DriftModel f κ H K) (ht : t ∈ Icc 0 T) :
    entropyDefect ρ w f κ σ t =
      entropyIntegral (ρ 0) - production ρ (smoothDrift H K) σ t (axisCost ρ w e₀) := by
  have hs := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hv := production_eq e₀ h.toClosedEntropySolution h.finite ht
    (hm.work ht h.toClosedEntropySolution)
  dsimp only [entropyDefect,entropyCeiling]
  rw [scoreEnergy_densityScore h.measurable h.nonneg,
    entropyIntegral_eq (h.mass 0 hs) (h.finiteAt h.finite 0 hs).entropy,hv]
  dsimp only [configurationMeasure,base]
  ring

/-- The selected law agrees with the input almost everywhere in time.
Its entropy dissipation is exact on every prefix, and its approach to
each time trace is strong in L¹. -/
structure ExactSolution (A : (Config N d → ℝ) → Prop) (ρ μ : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (H K : Fin d → Cell d → ℝ)
    (σ T : ℝ) : Prop where
  version : ParticleVersion ρ μ T
  selected : Selected μ w e F f κ σ T
  path : ResolvedPath A μ (axisCost μ w e) (smoothDrift H K) σ T
  equality : ∀ t ∈ Icc 0 T, entropyDefect μ w f κ σ t = 0

theorem Selected.exactSolution (e₀ : OrthonormalBasis (Fin d) ℝ E)
    (h : Selected μ w e₀ F f κ σ T) (ht : 0 ≤ T) (hσ : 0 ≤ σ)
    (hv : ParticleVersion ρ μ T) (hm : ObservedModel A e₀ F f κ H K)
    (h₀ : DeterminesEntropy A (ρ 0)) :
    ExactSolution A ρ μ w e₀ F f κ H K σ T := by
  have hr := h.resolved e₀ ht hσ hm (h₀.congr hv.initial)
  exact ⟨hv,h,hr,fun _ hs => (h.defect_formula e₀ hm.toDriftModel hs).trans
    (sub_eq_zero.mpr (hr.recovery hs).1.symm)⟩

end PeriodicFlow

end JabinWang
