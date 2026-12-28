import Checks.RepulsionMatched
import JabinWang.SolenoidalPerturbation

/-!
# All spectator directions are flat along the repulsive evolution
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

variable {p : (Fin N → Cell d) → ℝ} {k : ℕ} {j : Fin d} {e : Fin d → E}

variable (he : Orthonormal ℝ e) (hσ : 0 < σ)
    (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 (interaction j) σ σ T)

open PeriodicFlow

theorem transverse_period (j m : Fin d) (hne : j ≠ m)
    (i : Fin N) (t : ℝ) (a : Existence.Axis N d) :
    Function.Periodic (grad a (potential j))
      (t • (Pi.single i (Pi.single m 1) : Fin N → Cell d)) := by
  have he (l : Fin N) : (Pi.single i (Pi.single m 1) : Fin N → Cell d) l j = 0 := by
    by_cases hl : l = i <;> simp [hl,hne]
  intro x
  simp only [grad, gradient_row, row, sine, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, he, mul_zero, add_zero]

theorem mode_divergence (hN : 0 < N) (j : Fin d) (x : Fin N → Cell d) :
    -rate ≤ divergence (fun a => grad a (potential j)) x := by
  rw [divergence_gradient,laplacian hN]
  linarith only [mul_le_mul_of_nonneg_left (ceiling j x) rate_pos.le]

variable (hN : 0 < N) (hT : 0 < T)

include he hp hT in
theorem mode_equation : Equation ρ (fun a => grad a (potential j)) σ T := by
  obtain ⟨_,_,hs⟩ := (repulsive_pair j).split
  exact of_particles hT hs he (grad_test (potential_test j)) (fun i m => partial_eq j m i) hp

include he hσ hp hT hN

theorem uniform_labels (hs : s ∈ Icc 0 T) (a : Fin 1 ↪ Fin N) :
    marginalDensity (torusVolume d) a (ρ s) =ᵐ[base 1 d] fun _ => 1 :=
  (mode_equation he hp hT).uniform_one hσ rate_pos.le (mode_divergence hN j) hp.initial_law
    (particle_periods (b := fun a => grad a (potential j)) (fun i m => partial_eq j m i)) hs a

theorem uniform_path : UniformCoordinates ρ T :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ ht => uniform_labels he hσ hp hN hT ht

theorem flat_path (hs : s ∈ Icc 0 T) {m : Fin d} (hne : j ≠ m) (i : Fin N) :
    FlatDirection (ρ s) i m :=
  (mode_equation he hp hT).flat hσ rate_pos.le (mode_divergence hN j) hp.initial_law
    (transverse_period j m hne i) hs

end Checks.Repulsion

end JabinWang
