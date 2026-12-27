import JabinWang.InviscidObservable
import JabinWang.InviscidCurrent

/-!
# Time sources for arbitrary joint tests

Transposing the test within each odd pair commutes with a time cutoff.
This permits recovery of the whole joint law, including all observables
that need not be invariant under permutations.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset
open scoped ContDiff

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {K : Fin d → Cell d → ℝ} {τ t : ℝ} {φ : ℝ × (Fin N → Cell d) → ℝ}

theorem delortDrift_cutoff (hφ : MovingConfiguration φ)
    (η : ℝ → ℝ) (K : Fin d → Cell d → ℝ) (z : ℝ × (Fin N → Cell d)) :
    delortDrift K (fun z => φ z * η z.1) z = delortDrift K φ z * η z.1 := by
  simp only [delortDrift, div_mul_eq_mul_div, sum_mul]
  refine congrArg (· / (N : ℝ)) <| sum_congr rfl fun i _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  simp only [delortPair, particlePartial, swapped, jointPartial_mul_const (hφ.slice z.1)]
  ring

noncomputable def delortGenerator (e : Fin d → E) (F : Cell d → E)
    (K : Fin d → Cell d → ℝ) (τ : ℝ)
    (φ : ℝ × (Fin N → Cell d) → ℝ) (z : ℝ × (Fin N → Cell d)) :=
  regularParticleTest e F τ φ z + delortDrift K φ z

theorem delortGenerator_cutoff (hφ : MovingConfiguration φ) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (e : Fin d → E) (F : Cell d → E)
    (K : Fin d → Cell d → ℝ) (τ : ℝ) (z : ℝ × (Fin N → Cell d)) :
    delortGenerator e F K τ (fun z => φ z * η z.1) z =
      φ z * deriv η z.1 + delortGenerator e F K τ φ z * η z.1 := by
  have h := generator_cutoff hφ hη e F (fun _ _ => 0) τ z
  simp only [jointGenerator, jointDrift, mul_zero, sum_const_zero, zero_div, add_zero] at h
  unfold delortGenerator
  rw [h, delortDrift_cutoff hφ, add_mul, add_assoc]

theorem ParticleEquation.source (h : ParticleEquation ρ e F K τ t)
    (hp : ProbabilityData ρ t) (he : Orthonormal ℝ e)
    (hm : ∀ j, Measurable (K j)) (hφ : MovingConfiguration φ) :
    ∃ g, CutoffSource ρ φ g t := by
  rcases h with ha | ⟨_, ho, hd⟩
  · refine ⟨jointGenerator e F K τ φ, fun η hη => ?_⟩
    let ψ := fun z => φ z * η z.1
    have hψ := hφ.mul_time hη.smooth
    obtain ⟨hi, hq⟩ := ha.2 ψ hψ (hη.product φ)
    obtain ⟨hj, hv⟩ := jointDrift_integral he (ha.1 ψ hψ (hη.product φ))
    rw [← funext (generator_cutoff hφ hη.smooth e F K τ)]
    refine ⟨hi.add hj, ?_⟩
    unfold jointGenerator
    erw [integral_add hi hj, hv]
    exact hq
  refine ⟨delortGenerator e F K τ φ, fun η hη => ?_⟩
  let ψ := fun z => φ z * η z.1
  have hψ := hφ.mul_time hη.smooth
  obtain ⟨hi, hq⟩ := hd ψ hψ (hη.product φ)
  have hj := ho.delort_integrable hm hp hψ
  rw [← funext (delortGenerator_cutoff hφ hη.smooth e F K τ)]
  refine ⟨hi.add hj, ?_⟩
  unfold delortGenerator
  erw [integral_add hi hj]
  exact hq

end JabinWang.Inviscid
