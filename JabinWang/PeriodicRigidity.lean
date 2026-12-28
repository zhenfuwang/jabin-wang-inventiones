import JabinWang.PeriodicMixture

/-!
# Rigidity from entropy dissipation and a restricted family of tests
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

/-- The two laws admit the same family of tests at each scale. The two underlying equations can have different additional
drifts invisible to these tests. -/
def Shared (ρ μ : ℝ → Config N d → ℝ) (b : Axis N d → Config N d → ℝ)
    (σ T : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ k, Resolution k b ε ∧ Tested ρ b σ T k ∧ Tested μ b σ T k

theorem equal_of_distance (hp : Integrable p (base N d)) (hq : Integrable q (base N d))
    (h : (∫ x, ‖(p - q) x‖ ∂base N d)^2 ≤ 0) : p =ᵐ[base N d] q := by
  have hz := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  have hv := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (hp.sub hq).norm).mp hz
  filter_upwards [hv] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hx)

namespace Budget

variable (h : Budget ρ C T) (h' : Budget μ D T)
  (ht : 0 ≤ T) (hb : ∀ a, JointPeriodicTest (b a)) (hσ : 0 ≤ σ)
  (hr : Shared ρ μ b σ T)
include h h' ht hb hσ hr

/-- A quantitative version allowing slack in the two entropy inequalities. -/
theorem distance :
    (∫ x, ‖(ρ T - μ T) x‖ ∂base N d)^2 ≤
      4 * (production ρ b σ T C + production μ b σ T D) := by
  have ha := (h.average h' ht).reverse_zero ht hb hσ (by
    intro ε hε
    obtain ⟨k,hk,he,he'⟩ := hr ε hε
    exact ⟨_,hk,h.average_tested h' hb hk.toAveraging he he'⟩)
  linarith only [ha,h.average_production h' ht hb σ]

/-- If the entropy inequalities have zero right hand side then both
are equalities and the terminal densities agree almost everywhere.
Only the projected balances are needed. -/
theorem rigidity (hp : production ρ b σ T C ≤ 0) (hq : production μ b σ T D ≤ 0) :
    ρ T =ᵐ[base N d] μ T ∧ production ρ b σ T C = 0 ∧ production μ b σ T D = 0 := by
  have hv := h.distance h' ht hb hσ hr
  have he := le_trans (sq_nonneg _) hv
  exact ⟨equal_of_distance (h.terminal ht).integrable (h'.terminal ht).integrable (by
    linarith only [hv,hp,hq]),by linarith only [he,hp,hq],by linarith only [he,hp,hq]⟩

end Budget

end PeriodicFlow

end JabinWang
