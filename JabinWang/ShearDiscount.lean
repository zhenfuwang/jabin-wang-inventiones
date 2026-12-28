import JabinWang.ShearBalance

/-!
# Discounted elliptic inequalities under the space-time particle law
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}
/-- Discounting avoids iterating bounds for intermediate moments. -/
theorem discounted (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : ParticleEquationAt ρ ρ e (field e g) κ σ T)
    (hn : ∀ᵐ x ∂base N m, 0 ≤ ρ T x) (hu : PeriodicTest u) (hu₀ : ∀ y, 0 ≤ u y)
    (i : Fin N) {A : ℝ} (hA : 0 ≤ A) {v : Cell m → ℝ}
    (hi : Integrable (fun z => v (observe i z.2)) (particleLaw (base N m) ρ T))
    (hv : ∀ y, 0 ≤ v y) (hl : ∀ y, v y ≤ A * u y - σ * lap u y) :
    (∫ z, v (observe i z.2) ∂particleLaw (base N m) ρ T) ≤
      exp (A * T) * ∫ x, ρ 0 x * u (observe i x) ∂base N m := by
  let η := fun t : ℝ => exp (-A * t)
  have hη : ContDiff ℝ ∞ η := (contDiff_const.mul contDiff_id).exp
  have hd (t : ℝ) : deriv η t = -A * η t := by
    simpa only [η,mul_one,mul_comm] using (((hasDerivAt_id' t).const_mul (-A)).exp).deriv
  rw [← inv_mul_le_iff₀ (exp_pos _),← exp_neg,← neg_mul,← integral_const_mul]
  refine budget he hk h hn hu hu₀ hη (by simp [η]) (exp_pos _).le i (hi.const_mul _) ?_
  filter_upwards [particleLaw_time _ ρ T] with z hz
  have ht : η T ≤ η z.1 := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz.2 (neg_nonpos.mpr hA))
  refine (mul_le_mul ht (hl (observe i z.2)) (hv _) (exp_pos _).le).trans_eq ?_
  rw [heat,hd]
  ring

theorem elliptic (hδ : 0 < δ) (hs : 0 ≤ s) (hσ : 0 ≤ σ) (y : Cell m) :
    σ * k ^ 2 * s * ((m - 2 * (s + 1)) * barrier δ (s + 1) y + charge δ s y) ≤
      σ * k ^ 2 * s * barrier δ s y - σ * lap (barrier δ s) y := by
  have ha := mul_le_mul_of_nonneg_left (source_lower hδ hs y)
    (show 0 ≤ σ * k ^ 2 * s by positivity)
  have hh := congrArg (σ * ·) (lap_source hδ s y)
  dsimp only at hh
  linarith

def gainFactor (m : ℕ) (σ s : ℝ) := σ * k ^ 2 * s * (m - 2 * (s + 1))

theorem gainFactor_pos (hs : 0 < s) (hd : 2 * (s + 1) < m) (hσ : 0 < σ) :
    0 < gainFactor m σ s :=
  mul_pos (mul_pos (mul_pos hσ (sq_pos_of_pos k_pos)) hs) (sub_pos.mpr hd)

/-- Uniform in the regularization and in every parallel interaction.
The exponent improves by two under time integration. -/
theorem regularized_gain (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : ParticleEquationAt ρ ρ e (field e g) κ σ T)
    [IsFiniteMeasure (particleLaw (base N m) ρ T)]
    (hn : ∀ᵐ x ∂base N m, 0 ≤ ρ T x)
    (hδ : 0 < δ) (hs : 0 < s) (hd : 2 * (s + 1) < m) (hσ : 0 < σ) (i : Fin N) :
    (∫ z, barrier δ (s + 1) (observe i z.2) ∂particleLaw (base N m) ρ T) ≤
      exp (σ * k ^ 2 * s * T) * (∫ x, ρ 0 x * barrier δ s (observe i x) ∂base N m) /
        gainFactor m σ s := by
  rw [le_div_iff₀ (gainFactor_pos hs hd hσ),mul_comm,← integral_const_mul]
  have hi : Integrable (fun z => barrier δ (s + 1) (observe i z.2))
      (particleLaw (base N m) ρ T) := continuous_particle_integrable
    ((barrier_test m hδ _).1.continuous.comp ((observe i).continuous.comp continuous_snd))
  refine discounted (v := fun y => gainFactor m σ s * barrier δ (s + 1) y) he hk h hn
    (barrier_test m hδ s) (fun y => (barrier_pos hδ _ _).le) i (by positivity)
    (hi.const_mul _) (fun _ => mul_nonneg (gainFactor_pos hs hd hσ).le (barrier_pos hδ _ _).le)
    (fun y => le_trans ?_ (elliptic hδ hs.le hσ.le y))
  dsimp only
  rw [gainFactor,mul_assoc (σ * k ^ 2 * s)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (charge_nonneg hδ hs.le _))
    (by positivity)

end

end Shear

end JabinWang
