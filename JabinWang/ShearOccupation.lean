import JabinWang.ShearGain
import JabinWang.ShearScaling
import JabinWang.Proposition1

/-!
# From transverse occupation to integrable external currents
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
variable {θ : ℝ} {f : Cell (m+1) → ℝ}

theorem occupation (he : Orthonormal ℝ e) (hk : Parallel κ)
    (h : Proposition1Solution p ρ w e (field e g) f κ θ σ T)
    (hT : 0 ≤ T) (hσ : 0 < σ) (ha : 2 < a) (hd : a < m)
    (hi : InitialMoment p (a - 2)) : Occupation ρ T a := by
  haveI := particleLaw_finite (ν := torusVolume (m+1)) h.measurable h.nonneg h.mass
  intro i
  let s := (a - 2) / 2
  have hs : 0 < s := half_pos (sub_pos.mpr ha)
  have heq : 2 * (s + 1) = a := by unfold s; ring
  have hi' := hi.congr h.initial_law.symm i
  rw [show a - 2 = 2 * s by unfold s; ring] at hi'
  have hh := (gain he hk (h.equation_at T (right_mem_Icc.mpr hT))
    (ae_of_all _ (h.nonneg _)) (ae_of_all _ (h.nonneg _))
    (integrable_of_integral_eq_one h.initial.2) hs (heq.trans_lt hd) hσ i hi').1
  rwa [heq] at hh

def Controlled (g : Cell m → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᵐ y ∂torusVolume m, ‖g y‖ ≤ C * (1 + power a y)

theorem profile_controlled (m : ℕ) (t a : ℝ) : Controlled (profile (m := m) t a) a :=
  ⟨‖t‖,ae_of_all _ fun y => by
    rw [profile,norm_mul,Real.norm_of_nonneg (power_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)⟩

theorem Occupation.current [IsFiniteMeasure (particleLaw (base N m) ρ T)]
    (hi : Occupation ρ T a) (he : Orthonormal ℝ e)
    (hg : Measurable g) (hu : Controlled g a) :
    ParticleCurrent ρ (field e g) T := by
  intro i
  obtain ⟨C,hC⟩ := hu
  have hf : StronglyMeasurable (fun z : Slab N m => field e g (z.2 i)) :=
    (hg.comp ((observe i).continuous.measurable.comp measurable_snd)).stronglyMeasurable.smul
      stronglyMeasurable_const
  refine (((integrable_const (1 : ℝ)).add (hi i)).const_mul C).mono'
    hf.aestronglyMeasurable ?_
  filter_upwards [observe_ae ρ T i hC] with z hz
  rw [norm_field he]
  exact hz

end

end Shear

end JabinWang
