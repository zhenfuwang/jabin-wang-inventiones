import JabinWang.PeriodicGrowth
import JabinWang.PeriodicParticle
import JabinWang.RepulsivePotential

/-!
# Uniform square bounds for gradient interactions with a repulsive Laplacian mode
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

open PeriodicFlow

namespace RepulsivePotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × Config N d → E} {e : Fin d → E} {κ : KernelDistribution d}
  {K : Fin d → Cell d → ℝ} {B θ : ℝ}
  {a L V : ℝ} {U : Config N d → ℝ}

variable (h : RepulsivePotential κ K U B r a L V)

include h

theorem divergence_eq : divergence (fun a => grad a U) = fun x => -r * U x :=
  (divergence_gradient U).trans (funext h.laplacian)

theorem divergence_lower (x : Config N d) : -r ≤ divergence (fun a => grad a U) x := by
  rw [h.divergence_eq]
  linarith only [mul_le_mul_of_nonneg_left (h.ceiling x) h.rate.le]

theorem potential_variance : normSq U ≤ V - 1 := by
  have he := h.second
  have hi : Integrable (fun x => 1 - 2 * U x) (base N d) :=
    (integrable_const 1).sub (h.test.integral.const_mul 2)
  simp only [sub_sq,one_pow,mul_one] at he
  rw [integral_add hi (h.test.pow 2).integral,
    integral_sub (integrable_const _) (h.test.integral.const_mul _), integral_const_mul,
    h.centered] at he
  simp at he
  exact le_sub_iff_add_le'.mpr he

theorem divergence_moment : normSq (divergence (fun a => grad a U)) ≤ r^2 * (V-1) := by
  rw [h.divergence_eq]
  unfold normSq
  simp only [mul_pow,neg_sq,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.potential_variance (sq_nonneg _)

theorem square_bound (hT : 0 < T) (hσ : 0 < σ) (he : Orthonormal ℝ e)
    (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 κ θ σ T) (ht : t ∈ Icc 0 T) :
    MemLp (ρ t) 2 (base N d) ∧
      (∫ x, (ρ t x - 1)^2 ∂base N d) ≤ (envelope r (r^2 * (V-1)) T * min t 1)^2 :=
  (of_reversible hT h.toReversibleInteraction he hp).uniform_bound hσ h.rate.le
    h.divergence_lower hp.initial_law h.divergence_moment ht

end RepulsivePotential

end JabinWang
