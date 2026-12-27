import JabinWang.RepulsiveSquare
import JabinWang.PeriodicMarginals

/-!
# Linear marginal rates from a repulsive interaction potential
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

variable (hT : 0 < T) (hσ : 0 < σ) (he : Orthonormal ℝ e)
  (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 κ θ σ T)

include hT hσ he hp

theorem uniform_singleton (ht : t ∈ Icc 0 T) (u : Fin 1 ↪ Fin N) :
    marginalDensity (torusVolume d) u (ρ t) =ᵐ[base 1 d] fun _ => 1 :=
  (of_reversible hT h.toReversibleInteraction he hp).uniform_one hσ h.rate.le
    h.divergence_lower hp.initial_law (particle_periods (b := fun i => grad i U) h.gradient)
    ht u

theorem unique {τ : ℝ → Config N d → ℝ} {w' : Fin N → ℝ × Config N d → E}
    (hq : Proposition1Solution (fun _ => 1) τ w' e 0 0 κ θ σ T) (ht : t ∈ Icc 0 T) :
    ρ t =ᵐ[base N d] τ t :=
  (of_reversible hT h.toReversibleInteraction he hp).unique
    (of_reversible hT h.toReversibleInteraction he hq) hσ h.rate.le h.divergence_lower
    (initial_one hp.initial_law).1 (initial_one hq.initial_law).1
    (hp.initial_law.trans hq.initial_law.symm) ht

theorem marginal_rates (ht : t ∈ Icc 0 T) (hN : 1 < N) {k : ℕ} (u : Fin k ↪ Fin N) :
    let m := marginalDensity (torusVolume d) u (ρ t)
    let R := envelope r (r^2 * (V-1)) T * min t 1 * (k / N : ℝ)
    MemLp m 2 (base k d) ∧ (∫ x, (m x - 1)^2 ∂base k d) ≤ R^2 ∧
      eLpNorm (m - productDensity k (fun _ => 1)) 1 (base k d) ≤ ENNReal.ofReal R ∧
      absoluteKL (base k d) m ≤ ENNReal.ofReal (R^2) := by
  simp only [show productDensity k (fun _ : Cell d => (1:ℝ)) = fun _ => 1 by
    funext x; simp [productDensity]]
  exact PeriodicFlow.particle_bounds hT h.split he (grad_test h.test) h.gradient hp hσ
    h.rate.le h.divergence_lower h.divergence_moment ht hN u

end RepulsivePotential

end JabinWang
