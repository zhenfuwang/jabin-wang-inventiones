import JabinWang.PeriodicResolvedEntropy
import JabinWang.PeriodicEntropyContraction

/-!
# Entropy contraction using only a common class of observed tests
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

def Observed (A : (Config N d → ℝ) → Prop) (ρ : ℝ → Config N d → ℝ)
    (b : Axis N d → Config N d → ℝ) (σ T : ℝ) : Prop :=
  ∀ φ, JointPeriodicTest φ → A φ → BalanceOn ρ b σ T φ

theorem Observed.sufficient (he : Observed A ρ b σ T) (ha : Resolving A b)
    (hf : JointPeriodicTest φ) (hφ : A φ) : Resolves ρ b σ T φ := by
  intro ε hε
  obtain ⟨k,hk,hs,_,hn⟩ := ha φ hf hφ ε hε
  exact ⟨_,hk,fun x => he _ (hk.test.reflect x) (hs x),hn⟩

theorem DeterminesEntropy.congr (h : DeterminesEntropy A p) (hh : p =ᵐ[base N d] q) :
    DeterminesEntropy A q := by
  intro r hr
  have hi : entropyIntegral q = entropyIntegral p :=
    integral_congr_ae (hh.symm.mono fun _ hx => congrArg entropy hx)
  rw [hi]
  refine h r fun φ hf hφ => ?_
  have hu : (∫ x, p x * φ x ∂base N d) = ∫ x, q x * φ x ∂base N d :=
    integral_congr_ae (hh.mul (ae_eq_refl φ))
  simpa only [entropyTest,hu] using hr φ hf hφ

namespace Budget

variable (h : Budget ρ C T) (h' : Budget μ D T) (ht : 0 ≤ T)
  (hb : ∀ a, JointPeriodicTest (b a)) (hσ : 0 ≤ σ) (ha : Resolving A b)
  (he : Observed A ρ b σ T) (he' : Observed A μ b σ T)
  (hp : production ρ b σ T C ≤ entropyIntegral (ρ 0))
  (hq : production μ b σ T D ≤ entropyIntegral (μ 0))

include h h' ht hb hσ ha he he' hp hq

/-- The midpoint is tested against the projected equation. Neither
constituent needs to solve that equation on all observables. -/
theorem observed_contraction (h₀ : DeterminesEntropy A (halfSum (ρ 0) (μ 0))) :
    (∫ x, ‖(ρ T - μ T) x‖ ∂base N d)^2 / 8 ≤ jensenShannon (ρ T) (μ T) ∧
    jensenShannon (ρ T) (μ T) ≤ jensenShannon (ρ 0) (μ 0) := by
  have ho : Observed A (blend ρ μ) b σ T := fun φ hf hφ =>
    h.average_balance h' hb hf (he φ hf hφ) (he' φ hf hφ)
  have hv := (h.average h' ht)
  have hu : entropyIntegral (halfSum (ρ 0) (μ 0)) ≤
      production (blend ρ μ) b σ T (blend C D) :=
    h₀ _ fun _ hf hφ => hv.reverse_test ht hb hσ hf (ho.sufficient ha hf hφ)
  have hm := h.average_production h' ht hb σ
  rw [h.average_identity h' ht hb σ] at hu hm
  constructor
  · linarith only [hm]
  · conv_rhs => rw [jensenShannon]
    linarith only [hu,hp,hq]

theorem observed_unique (h₀ : DeterminesEntropy A (ρ 0))
    (hi : ρ 0 =ᵐ[base N d] μ 0) : ρ T =ᵐ[base N d] μ T := by
  have hh : halfSum (ρ 0) (μ 0) =ᵐ[base N d] ρ 0 := by
    filter_upwards [hi] with x hx
    rw [halfSum,hx]
    ring
  have hv := h.observed_contraction h' ht hb hσ ha he he' hp hq (h₀.congr hh.symm)
  apply equal_of_distance (h.terminal ht).integrable (h'.terminal ht).integrable
  linarith only [hv.1,hv.2,jensenShannon_zero hi]

end Budget

end PeriodicFlow

end JabinWang
