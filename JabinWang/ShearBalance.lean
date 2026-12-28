import JabinWang.ShearWeak
import JabinWang.ShearComparison
import JabinWang.MovingIntegrals
import JabinWang.PrefixEquation

/-!
# Heat testing at both endpoints of a particle evolution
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
theorem observe_ae (ρ : ℝ → State N m → ℝ) (T : ℝ) (i : Fin N)
    {P : Cell m → Prop} (ha : ∀ᵐ y ∂torusVolume m, P y) :
    ∀ᵐ z ∂particleLaw (base N m) ρ T, P (observe i z.2) :=
  (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae
    ((observe_preserving m i).quasiMeasurePreserving.ae ha))

theorem pairing_integrable (hp : Integrable p (base N m)) (i : Fin N) (hu : PeriodicTest u) :
    Integrable (fun x => p x * u (observe i x)) (base N m) := by
  obtain ⟨C,hC⟩ := hu.bounded
  simpa only [mul_comm] using hp.bdd_mul
    (hu.1.continuous.comp (observe i).continuous).aestronglyMeasurable
    (show ∃ B, ∀ x, ‖u (observe i x)‖ ≤ B from ⟨C,fun x => hC _⟩)

theorem balance (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : ParticleEquationAt ρ ρ e (field e g) κ σ T)
    (hu : PeriodicTest u) (hη : ContDiff ℝ ∞ η) (i : Fin N) :
    Integrable (fun z => heat σ u η z.1 (observe i z.2)) (particleLaw (base N m) ρ T) ∧
    (∫ z, heat σ u η z.1 (observe i z.2) ∂particleLaw (base N m) ρ T) +
      (∫ x, ρ 0 x * (u (observe i x) * η 0) ∂base N m) =
      (∫ x, ρ T x * (u (observe i x) * η T) ∂base N m) := by
  have hp := lift_test hu i
  have ha : MovingConfiguration (fun z => lift i u z.2) :=
    ⟨hp.1.comp contDiff_snd,fun _ => hp.2.1⟩
  have hx := (h (probe i u η) (ha.mul_time hη)).2
  rw [hk.no_action he hu,add_zero] at hx
  have hd : regularParticleTest e (field e g) σ (probe i u η) =
      (fun z => heat σ u η z.1 (observe i z.2)) := funext (regular he g σ hu hη i)
  rw [hd] at hx
  exact hx

/-- Testing the equation against a nonnegative space-time
supersolution controls its source by the initial pairing. -/
theorem budget (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : ParticleEquationAt ρ ρ e (field e g) κ σ T)
    (hn : ∀ᵐ x ∂base N m, 0 ≤ ρ T x) (hu : PeriodicTest u) (hu₀ : ∀ y, 0 ≤ u y)
    (hη : ContDiff ℝ ∞ η) (h₀ : η 0 = 1) (hT : 0 ≤ η T) (i : Fin N)
    {v : Slab N m → ℝ} (hi : Integrable v (particleLaw (base N m) ρ T))
    (hl : ∀ᵐ z ∂particleLaw (base N m) ρ T, v z ≤ -heat σ u η z.1 (observe i z.2)) :
    (∫ z, v z ∂particleLaw (base N m) ρ T) ≤ ∫ x, ρ 0 x * u (observe i x) ∂base N m := by
  obtain ⟨hi',hb⟩ := balance he hk h hu hη i
  have hl' := integral_mono_ae hi hi'.neg hl
  simp only [Pi.neg_apply,integral_neg] at hl'
  simp only [h₀,mul_one] at hb
  have ht : 0 ≤ ∫ x, ρ T x * (u (observe i x) * η T) ∂base N m :=
    integral_nonneg_of_ae (hn.mono fun _ hx => mul_nonneg hx (mul_nonneg (hu₀ _) hT))
  linarith

end

end Shear

end JabinWang
