import JabinWang.PeriodicResolvedStability
import JabinWang.StrongTrace

/-!
# Entropy and strong continuity from a restricted class of balances
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {C D : ℝ → Axis N d → ℝ} {μ : ℝ → Config N d → ℝ}
  {B ε : ℝ}

variable {A : (Config N d → ℝ) → Prop}

/-- At every time the entropy inequality and the restricted weak
equation hold with the same functions C and b. -/
structure ResolvedPath (A : (Config N d → ℝ) → Prop) (ρ : ℝ → Config N d → ℝ)
    (C : ℝ → Axis N d → ℝ) (b : Axis N d → Config N d → ℝ) (σ T : ℝ) : Prop where
  time : 0 ≤ T
  smooth : ∀ a, JointPeriodicTest (b a)
  diffusion : 0 ≤ σ
  tests : Resolving A b
  budget : ∀ s ∈ Icc 0 T, Budget ρ C s
  balance : Observed A ρ b σ T
  inequality : ∀ s ∈ Icc 0 T, production ρ b σ s C ≤ entropyIntegral (ρ 0)
  initial : DeterminesEntropy A (ρ 0)

namespace ResolvedPath

variable (h : ResolvedPath A ρ C b σ T)
include h

theorem full : Budget ρ C T := h.budget T (right_mem_Icc.mpr h.time)

theorem on_prefix (ht : t ∈ Icc 0 T) : Observed A ρ b σ t :=
  fun φ hf hφ _ hs => h.balance φ hf hφ _ (Icc_subset_Icc_right ht.2 hs)

theorem recovery (ht : t ∈ Icc 0 T) :
    production ρ b σ t C = entropyIntegral (ρ 0) ∧ DeterminesEntropy A (ρ t) :=
  (h.budget t ht).recover ht.1 h.smooth h.diffusion h.tests (h.on_prefix ht)
    h.initial (h.inequality t ht)

theorem entropy_continuous : ContinuousOn (fun t => entropyIntegral (ρ t)) (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' h.full.cost left_mem_uIcc
  have hw := intervalIntegral.continuousOn_primitive_interval'
    (h.full.work_integrable h.time h.smooth) left_mem_uIcc
  rw [uIcc_of_le h.time] at hc hw
  have ha : ContinuousOn (fun _ : ℝ => entropyIntegral (ρ 0)) (Icc 0 T) := continuousOn_const
  have hb : ContinuousOn (fun _ : ℝ => σ) (Icc 0 T) := continuousOn_const
  refine ((ha.sub (hb.mul hc)).sub hw).congr ?_
  intro t ht
  have hv := (h.recovery ht).1
  unfold production at hv
  dsimp only
  linarith only [hv]

theorem log_continuous :
    ContinuousOn (fun t => logPairing (base N d) (ρ t) (ρ t)) (Icc 0 T) :=
  h.entropy_continuous.congr fun t ht => (entropyIntegral_eq (h.full.mass t ht)
    (h.budget t ht).finite).symm

theorem pairing (hf : JointPeriodicTest φ) (hφ : A φ) :
    ContinuousOn (fun t => ∫ x, ρ t x * φ x ∂base N d) (Icc 0 T) :=
  (h.balance φ hf hφ).continuous h.time (h.full.localTrace.integrable h.full.nonneg h.full.mass
    (right_mem_Icc.mpr h.time) (generator_test h.smooth σ hf))

/-- One small-gap observable per accuracy suffices, even at T. -/
theorem strong_integral (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => ∫ x, ‖(ρ s - ρ t) x‖ ∂base N d) (𝓝[Icc 0 T] t) (𝓝 0) := by
  have hp := (h.budget t ht).terminal ht.1
  refine tendsto_l1_integral_of_small_gaps hp (h.full.measurable t ht)
    ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun s hs =>
      ⟨(h.budget s hs).terminal hs.1,h.full.measurable s hs⟩)
    (fun ε hε => ?_) (h.log_continuous t ht).tendsto
  obtain ⟨φ,hf,hφ,hgap⟩ := (h.recovery ht).2.small_gap hp hε
  exact ⟨_,hf.observable,hgap,(h.pairing hf hφ t ht).tendsto⟩

end ResolvedPath

end PeriodicFlow

end JabinWang
