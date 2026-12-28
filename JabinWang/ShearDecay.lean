import JabinWang.ShearModes
import JabinWang.ShearBalance
import JabinWang.InviscidObservable

/-!
# Exact decay of transverse moments from compactly supported tests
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
def moment (p : State N m → ℝ) (i : Fin N) (u : Cell m → ℝ) :=
  ∫ x, p x * u (observe i x) ∂base N m

theorem moment_congr {q : State N m → ℝ} (h : p =ᵐ[base N m] q) (i : Fin N) (u : Cell m → ℝ) :
    moment p i u = moment q i u :=
  integral_congr_ae (h.mul (ae_eq_refl _))

def integrating (c : ℝ) (t : ℝ) := exp (c * t)

theorem integrating_smooth (c : ℝ) : ContDiff ℝ ∞ (integrating c) :=
  (contDiff_const.mul contDiff_id).exp

theorem integrating_deriv (c t : ℝ) : deriv (integrating c) t = c * integrating c t := by
  simpa only [integrating,mul_one,mul_comm] using (((hasDerivAt_id' t).const_mul c).exp).deriv

theorem probe_moving (hu : PeriodicTest u) (hη : ContDiff ℝ ∞ η) (i : Fin N) :
    MovingConfiguration (probe i u η) := by
  have hp := lift_test hu i
  have ha : MovingConfiguration (fun z => lift i u z.2) :=
    ⟨hp.1.comp contDiff_snd,fun _ => hp.2.1⟩
  exact ha.mul_time hη

theorem compensated_test (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : CompactParticleEquation ρ e (field e g) κ σ T)
    (hu : PeriodicTest u) {l : ℝ} (hl : ∀ y, lap u y = -l * u y) (i : Fin N) :
    Inviscid.CutoffSource ρ (probe i u (integrating (σ*l))) (fun _ => 0) T := by
  intro η hη
  let χ := fun t => η t * integrating (σ*l) t
  have hχ : EarlyTest T χ := hη.mul (integrating_smooth _)
  have hx := h (probe i u χ) (probe_moving hu hχ.smooth i) (hχ.product _)
  rw [hk.no_action he hu,add_zero] at hx
  have heq : regularParticleTest e (field e g) σ (probe i u χ) =
      fun z => probe i u (integrating (σ*l)) z * deriv η z.1 + 0 * η z.1 := by
    funext z
    rw [regular he g σ hu hχ.smooth,heat,hl]
    have hd : deriv χ z.1 = deriv η z.1 * integrating (σ*l) z.1 +
        η z.1 * deriv (integrating (σ*l)) z.1 :=
      deriv_fun_mul (hη.smooth.differentiable (by simp) _)
        ((integrating_smooth _).differentiable (by simp) _)
    rw [hd,integrating_deriv,probe,lift,Function.comp_apply]
    unfold χ
    ring
  have h₀ (x : State N m) :
      probe i u (integrating (σ*l)) (0,x) * η 0 = probe i u χ (0,x) := by
    simp only [probe,χ,integrating,mul_zero,exp_zero,mul_one]
  simp only [h₀]
  rwa [heq] at hx

/-- Testing a heat eigenfunction after multiplication by its
integrating factor makes its compensated moment constant. -/
theorem decay (hT : 0 ≤ T) (he : Orthonormal ℝ e) (hk : Parallel κ)
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g) κ σ T)
    (hu : PeriodicTest u) {l : ℝ} (hl : ∀ y, lap u y = -l * u y) (i : Fin N) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), moment (ρ t) i u =
      exp (-(σ*l) * t) * moment (ρ 0) i u := by
  have hφ := probe_moving hu (integrating_smooth (σ*l)) i
  have hb := (compensated_test he hk h hu hl i).balance hp hT hφ
  refine ae_Icc_of_interior fun s hs => ?_
  haveI := hp.spacetime_finite hs.2.le
  have hi := (hp.spacetime_integral (Ioo_subset_Icc_self hs)
    (continuous_particle_integrable hφ.smooth.continuous)).2
  have hj := hb.endpoints hs.1.le hs.2 hi (by simp)
  filter_upwards [hj] with t ht
  simp only [probe,lift,Function.comp_apply,integrating,mul_zero,exp_zero,mul_one,
    integral_zero,intervalIntegral.integral_zero,sub_eq_zero,← mul_assoc,integral_mul_const] at ht
  rw [neg_mul,exp_neg,← div_eq_inv_mul,eq_div_iff (exp_pos _).ne']
  exact ht

end

end Shear

end JabinWang
