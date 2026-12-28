import JabinWang.PeriodicRigidity

/-!
# Jensen–Shannon contraction and uniqueness for finite entropy solutions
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

theorem jensenShannon_zero (he : p =ᵐ[base N d] q) : jensenShannon p q = 0 := by
  have ha : halfSum p q =ᵐ[base N d] q := by
    filter_upwards [he] with x hx
    rw [halfSum,hx]
    ring
  have hv {f : Config N d → ℝ} (hg : f =ᵐ[base N d] q) :
      entropyIntegral f = entropyIntegral q :=
    integral_congr_ae (hg.mono fun _ hx => congrArg entropy hx)
  rw [jensenShannon,hv he,hv ha]
  ring

namespace Budget

variable (h : Budget ρ C T) (h' : Budget μ D T) (ht : 0 ≤ T)
  (he : Equation ρ b σ T) (he' : Equation μ b σ T)
  (hσ : 0 ≤ σ) (hp : production ρ b σ T C ≤ entropyIntegral (ρ 0))
  (hq : production μ b σ T D ≤ entropyIntegral (μ 0))
include h ht he hσ hp

theorem equality : production ρ b σ T C = entropyIntegral (ρ 0) :=
  hp.antisymm (h.reverse ht he hσ).2

include h' he' hq

/-- Weak solutions of the same equation obeying the entropy inequality
contract Jensen–Shannon divergence. In particular their L¹ distance
is bounded using only the initial entropies and that of the midpoint. -/
theorem contraction :
    (∫ x, ‖(ρ T - μ T) x‖ ∂base N d)^2 / 8 ≤ jensenShannon (ρ T) (μ T) ∧
    jensenShannon (ρ T) (μ T) ≤ jensenShannon (ρ 0) (μ 0) := by
  have ha := h.average h' ht
  have hv : Equation (blend ρ μ) b σ T := ⟨he.smooth,ha.measurable,ha.nonneg,ha.mass,ha.trace,
    fun φ hf => h.average_balance h' he.smooth hf (he.balance φ hf) (he'.balance φ hf)⟩
  have hu := (ha.reverse ht hv hσ).2
  have hm := h.average_production h' ht he.smooth σ
  rw [h.average_identity h' ht he.smooth σ] at hu hm
  constructor
  · linarith only [hm]
  · conv_rhs => rw [jensenShannon]
    unfold blend at hu
    linarith only [hu,hp,hq]

theorem unique (h₀ : ρ 0 =ᵐ[base N d] μ 0) : ρ T =ᵐ[base N d] μ T := by
  have hv := h.contraction h' ht he he' hσ hp hq
  apply equal_of_distance (h.terminal ht).integrable (h'.terminal ht).integrable
  linarith only [hv.1,hv.2,jensenShannon_zero h₀]

end Budget

end PeriodicFlow

end JabinWang
