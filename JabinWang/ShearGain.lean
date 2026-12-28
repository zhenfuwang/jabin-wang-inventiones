import JabinWang.ShearDiscount

/-!
# A two-power gain for transverse occupation measures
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
def InitialMoment (p : State N m → ℝ) (a : ℝ) : Prop :=
  ∀ i : Fin N, Integrable (fun x => p x * power a (observe i x)) (base N m)

def Occupation (ρ : ℝ → State N m → ℝ) (T a : ℝ) : Prop :=
  ∀ i : Fin N, Integrable (fun z => power a (observe i z.2)) (particleLaw (base N m) ρ T)

theorem InitialMoment.congr {q : State N m → ℝ} (hi : InitialMoment p a)
    (he : p =ᵐ[base N m] q) : InitialMoment q a :=
  fun i => (hi i).congr (he.mul (ae_eq_refl (fun x => power a (observe i x))))

theorem Occupation.mono (hm : 0 < m) (hi : Occupation ρ T a) (hle : b ≤ a) :
    Occupation ρ T b := by
  intro i
  refine (hi i).mono' ((power_measurable m b).comp
    ((observe i).continuous.measurable.comp measurable_snd)).aestronglyMeasurable ?_
  filter_upwards [observe_ae ρ T i (radius_pos hm)] with z hz
  rw [Real.norm_of_nonneg (power_nonneg _ _)]
  exact power_mono hz hle

/-- An estimate on the entire interval with no dependence on the
population, on the external shear or on the parallel kernel. -/
theorem gain (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : ParticleEquationAt ρ ρ e (field e g) κ σ T)
    [IsFiniteMeasure (particleLaw (base N m) ρ T)]
    (hn : ∀ᵐ x ∂base N m, 0 ≤ ρ T x) (h₀ : ∀ᵐ x ∂base N m, 0 ≤ ρ 0 x)
    (hI : Integrable (ρ 0) (base N m))
    (hs : 0 < s) (hd : 2 * (s + 1) < m) (hσ : 0 < σ) (i : Fin N)
    (hi : Integrable (fun x => ρ 0 x * power (2 * s) (observe i x)) (base N m)) :
    Integrable (fun z => power (2 * (s + 1)) (observe i z.2)) (particleLaw (base N m) ρ T) ∧
    (∫ z, power (2 * (s + 1)) (observe i z.2) ∂particleLaw (base N m) ρ T) ≤
      distanceFactor m ^ (s + 1) * (exp (σ * k ^ 2 * s * T) *
        (∫ x, ρ 0 x * power (2 * s) (observe i x) ∂base N m) / gainFactor m σ s) := by
  have hm : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  have ha := observe_ae ρ T i (radius_regular hm)
  have hf : Measurable (fun z : Slab N m => observe i z.2) :=
    (observe i).continuous.measurable.comp measurable_snd
  have hv := barrier_fatou (p := fun _ => 1)
    (B := exp (σ * k ^ 2 * s * T) *
      (∫ x, ρ 0 x * power (2 * s) (observe i x) ∂base N m) / gainFactor m σ s)
    hm (show 0 ≤ s + 1 by linarith) hf ha
    measurable_const (ae_of_all _ fun _ => zero_le_one)
  simp only [one_mul] at hv
  apply hv
  intro δ hδ
  refine ⟨continuous_particle_integrable ((barrier_test m hδ.1 _).1.continuous.comp
    ((observe i).continuous.comp continuous_snd)),
    (regularized_gain he hk h hn hδ.1 hs hd hσ i).trans ?_⟩
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    (gainFactor_pos hs hd hσ).le
  have hu : ∀ᵐ x ∂base N m, ρ 0 x * barrier δ s (observe i x) ≤
      ρ 0 x * power (2 * s) (observe i x) := by
    filter_upwards [h₀,(observe_preserving m i).quasiMeasurePreserving.ae
      (radius_regular hm)] with x hx hy
    exact mul_le_mul_of_nonneg_left (barrier_le hδ.1.le hs.le hy.1 hy.2) hx
  exact integral_mono_ae (pairing_integrable hI i (barrier_test m hδ.1 s)) hi hu

end

end Shear

end JabinWang
