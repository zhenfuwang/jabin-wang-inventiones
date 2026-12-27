import JabinWang.InviscidJoint

/-!
# Time cutoffs for an observable with a specified generator

The generator may use the ordinary interaction or the transposed
Delort interaction. All identities are with respect to the original
particle law and require no regularity in time of the density.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {s t : ℝ} {φ g : ℝ × (Fin N → Cell d) → ℝ}

def CutoffSource (ρ : ℝ → (Fin N → Cell d) → ℝ) (φ g : ℝ × (Fin N → Cell d) → ℝ)
    (t : ℝ) : Prop :=
  let μ := particleLaw (jointVolume N d) ρ t
  ∀ η, EarlyTest t η →
    Integrable (fun z => φ z * deriv η z.1 + g z * η z.1) μ ∧
      (∫ z, φ z * deriv η z.1 + g z * η z.1 ∂μ) +
        (∫ x, ρ 0 x * (φ (0, x) * η 0) ∂jointVolume N d) = 0

namespace CutoffSource

theorem integrable_prefix (h : CutoffSource ρ φ g t) (hs : s ∈ Ioo 0 t) :
    Integrable g (particleLaw (jointVolume N d) ρ s) := by
  obtain ⟨η, hη, h1⟩ := early_cutoff hs.1.le hs.2
  refine ((h η hη).1.mono_measure (particleLaw_mono _ ρ hs.2.le)).congr ?_
  filter_upwards [particleLaw_time (jointVolume N d) ρ s] with z hz
  have hu : η z.1 = 1 := (h1 z.1 hz).eq_of_nhds
  have hd : deriv η z.1 = 0 := (h1 z.1 hz).deriv_eq.trans (deriv_const _ _)
  rw [hu, hd, mul_one, mul_zero, zero_add]

theorem balance (h : CutoffSource ρ φ g t) (hp : ProbabilityData ρ t)
    (ht : 0 ≤ t) (hφ : MovingConfiguration φ) :
    InteriorBalance (fun s => ∫ x, ρ s x * φ (s, x) ∂jointVolume N d)
      (fun s => ∫ x, ρ s x * g (s, x) ∂jointVolume N d) t := by
  intro η hη
  let μ := particleLaw (jointVolume N d) ρ t
  let p := fun s => ∫ x, ρ s x * φ (s, x) ∂jointVolume N d
  let a := fun z => φ z * deriv η z.1
  let b := fun z => g z * η z.1
  haveI : IsFiniteMeasure μ := hp.spacetime_finite le_rfl
  have hd := hη.smooth.continuous_deriv (by simp)
  have hd' := hd.intervalIntegrable (μ := volume) 0 t
  have ha : Integrable a μ := continuous_particle_integrable
    (hφ.smooth.continuous.mul (hd.comp continuous_fst))
  obtain ⟨hi, heq⟩ := h η hη
  have hb : Integrable b μ :=
    (hi.sub ha).congr (ae_of_all _ fun z => add_sub_cancel_left (a z) (b z))
  have h₀ : (∫ x, ρ 0 x * (φ (0, x) * η 0) ∂jointVolume N d) = p 0 * η 0 := by
    simp only [p, ← mul_assoc, integral_mul_const]
  obtain ⟨ha', hia⟩ := hp.spacetime_integral (right_mem_Icc.mpr ht) ha
  have hb' := (hp.spacetime_integral (right_mem_Icc.mpr ht) hb).1
  change (∫ z, a z + b z ∂μ) + _ = 0 at heq
  rw [integral_add ha hb, h₀, ha', hb'] at heq
  simp only [a, b, ← mul_assoc, integral_mul_const] at heq hia
  simp only [sub_mul]
  erw [intervalIntegral.integral_sub hia (hd'.const_mul (p 0)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.smooth.differentiable (by simp) x) hd',
    hη.terminal]
  unfold p at heq
  unfold jointVolume at *
  linarith only [heq]

end CutoffSource
end JabinWang.Inviscid
