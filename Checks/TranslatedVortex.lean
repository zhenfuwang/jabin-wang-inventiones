import JabinWang.TaylorGreenPressure
import JabinWang.FluidViscosityLimit

/-!
# A translating Taylor–Green vortex with arbitrary spatial mean
-/

namespace JabinWang

namespace Checks.TranslatedVortex

open MeasureTheory Set Fluid TaylorGreen

noncomputable section

def field (m : Cell 2) (σ : ℝ) := relativeVelocity (-m) (velocity σ)

def potential (m : Cell 2) (σ : ℝ) := inFrame (-m) (TaylorGreen.pressure σ)

theorem solves (m : Cell 2) (σ T : ℝ) : Equation5 (field m σ) (potential m σ) σ T :=
  (equation5 σ T).galilean (velocity_smooth σ) (smooth_pressure σ) (-m)

theorem spatial_mean (m : Cell 2) (σ t : ℝ) (j : Fin 2) :
    mean (field m σ j) t = m j := by
  rw [field,(velocity_smooth σ).mean_relative,mean_velocity,Pi.neg_apply,zero_sub,neg_neg]

theorem initial (m : Cell 2) (σ τ : ℝ) (j : Fin 2) (x : Cell 2) :
    field m σ j (0,x) = field m τ j (0,x) := by
  by_cases hj : j = 0 <;> simp [field,relativeVelocity_apply,velocity,hj,sc,cs,amplitude]

/-- Any smooth flow starting from this translating initial field
coincides with the explicit solution, even when the mean is nonzero. -/
theorem unique {σ T : ℝ} {u : Velocity} {p : Scalar} (m : Cell 2) (hT : 0 < T)
    (hσ : 0 ≤ σ) (hu : SmoothVelocity u) (hp : Smooth p) (he : Equation5 u p σ T)
    (hi : ∀ j x, u j (0,x) = field m 0 j (0,x)) :
    ∀ t ∈ Icc 0 T, ∀ j x, u j (t,x) = field m σ j (t,x) :=
  (he.unique (solves m σ T) hu ((velocity_smooth _).relative _) hp
    ((smooth_pressure _).in_frame _) hT hσ (fun j x => (hi j x).trans (initial m 0 σ j x))).1

theorem euler_rate (m : Cell 2) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ t ∈ Icc 0 T,
      h1Gap (field m σ) (field m 0) t ≤ C * σ * t := by
  obtain ⟨C,hC,h⟩ := (solves m 0 T).euler_rate ((velocity_smooth _).relative _)
    ((smooth_pressure _).in_frame _) hT
  exact ⟨C,hC,fun σ hσ => h ((velocity_smooth σ).relative _) ((smooth_pressure σ).in_frame _)
    hσ (solves m σ T) (initial m σ 0)⟩

end

end Checks.TranslatedVortex

end JabinWang
