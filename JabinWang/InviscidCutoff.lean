import JabinWang.InviscidJoint

/-!
# Recovering time derivatives from compact tests

The initial contribution in the particle equation gives the initial
observation in the weak time derivative. The generator itself needs
to be integrable only on strict prefixes of the time interval.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {K : Fin d → Cell d → ℝ} {τ s t : ℝ} {φ : ℝ × (Fin N → Cell d) → ℝ}

namespace JointEquation

theorem integrable_prefix (h : JointEquation ρ e F K τ t) (hφ : MovingConfiguration φ)
    (hv : InvariantTest φ) (hs : s ∈ Ioo 0 t) :
    Integrable (jointGenerator e F K τ φ) (particleLaw (jointVolume N d) ρ s) := by
  obtain ⟨η, hη, h1⟩ := early_cutoff hs.1.le hs.2
  obtain ⟨hi, hj, _⟩ := h _ (hφ.mul_time hη.smooth) (hv.mul_time η) (hη.product φ)
  have hg : Integrable (jointGenerator e F K τ (fun z => φ z * η z.1))
      (particleLaw (jointVolume N d) ρ t) := hi.add hj
  refine (hg.mono_measure (particleLaw_mono _ ρ hs.2.le)).congr ?_
  filter_upwards [particleLaw_time (jointVolume N d) ρ s] with z hz
  have hu : η z.1 = 1 := (h1 z.1 hz).eq_of_nhds
  have hd : deriv η z.1 = 0 := (h1 z.1 hz).deriv_eq.trans (deriv_const _ _)
  rw [generator_cutoff hφ hη.smooth, hu, hd, mul_one, mul_zero, zero_add]

theorem balance (h : JointEquation ρ e F K τ t) (hp : ProbabilityData ρ t)
    (ht : 0 ≤ t) (hφ : MovingConfiguration φ) (hv : InvariantTest φ) :
    InteriorBalance (fun s => ∫ x, ρ s x * φ (s, x) ∂jointVolume N d)
      (fun s => ∫ x, ρ s x * jointGenerator e F K τ φ (s, x) ∂jointVolume N d) t := by
  intro η hη
  let μ := particleLaw (jointVolume N d) ρ t
  let p := fun s => ∫ x, ρ s x * φ (s, x) ∂jointVolume N d
  let g := jointGenerator e F K τ φ
  let a := fun z => φ z * deriv η z.1
  let b := fun z => g z * η z.1
  let ψ := fun z => φ z * η z.1
  haveI : IsFiniteMeasure μ := hp.spacetime_finite le_rfl
  have hd := hη.smooth.continuous_deriv (by simp)
  have hd' := hd.intervalIntegrable (μ := volume) 0 t
  have ha : Integrable a μ := continuous_particle_integrable
    (hφ.smooth.continuous.mul (hd.comp continuous_fst))
  have he : jointGenerator e F K τ ψ = fun z => a z + b z :=
    funext (generator_cutoff hφ hη.smooth _ _ _ _)
  obtain ⟨hi, hj, heq⟩ := h ψ (hφ.mul_time hη.smooth) (hv.mul_time η) (hη.product φ)
  have hb : Integrable b μ := by
    have hg : Integrable (jointGenerator e F K τ ψ) μ := hi.add hj
    rw [he] at hg
    exact (hg.sub ha).congr (ae_of_all _ fun z => add_sub_cancel_left (a z) (b z))
  have h₀ : (∫ x, ρ 0 x * ψ (0, x) ∂jointVolume N d) = p 0 * η 0 := by
    simp only [ψ, p, ← mul_assoc, integral_mul_const]
  obtain ⟨ha', hia⟩ := hp.spacetime_integral (right_mem_Icc.mpr ht) ha
  have hb' := (hp.spacetime_integral (right_mem_Icc.mpr ht) hb).1
  rw [he, integral_add ha hb, h₀, ha', hb'] at heq
  simp only [a, b, ← mul_assoc, integral_mul_const] at heq hia
  simp only [sub_mul]
  erw [intervalIntegral.integral_sub hia (hd'.const_mul (p 0)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.smooth.differentiable (by simp) x) hd',
    hη.terminal]
  unfold g p at heq
  unfold jointVolume at *
  linarith only [heq]

end JointEquation
end JabinWang.Inviscid
