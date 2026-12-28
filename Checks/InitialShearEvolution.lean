import Checks.InitialShearLaw
import Checks.RepulsionNonuniform
import Checks.RepulsionSingular
import JabinWang.MomentAverage
import JabinWang.Noninteracting

/-!
# Theorem 1 from initial data with an infinite drift moment
-/

namespace JabinWang
namespace Checks.InitialShear

open MeasureTheory Set Real PeriodicFlow
open scoped ENNReal Topology RealInnerProductSpace

variable {N k : ℕ} {T σ s : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

open Existence Repulsion Filter

variable {μ : ℝ → Config N 2 → ℝ}
  {v : Fin N → SpaceTime N 2 → EuclideanSpace ℝ (Fin 2)}

/-- The singular system and its smooth comparison share the same
density and the same gradient, including for the biased initial law. -/
structure Evolution (ρ : ℝ → Config N 2 → ℝ)
    (w : Fin N → SpaceTime N 2 → EuclideanSpace ℝ (Fin 2)) (σ T : ℝ) : Prop where
  solution : Proposition1Solution (initial N 1) ρ w shearBasis (shearField singularProfile)
    0 singularInteraction σ σ T
  comparison : Proposition1Solution (initial N 1) ρ w shearBasis 0 0 (interaction 1) σ σ T
  theorem1 : Theorem1 ρ (fun _ _ => 1) shearBasis (shearField singularProfile)
    0 singularInteraction T σ σ 1
  complement : ∀ t ∈ Icc 0 T, UniformComplement (singleAxis 1) (ρ t)
  moments : ∀ f : Cell 2 → ℝ, Integrable f (torusVolume 2) → ∀ i : Fin N,
    Integrable (fun z => f (z.2 i)) (particleLaw (base N 2) ρ T)
  equality : ∀ t ∈ Icc 0 T, entropyDefect ρ w 0 singularInteraction σ t = 0
  unique : ∀ μ v, CompactEntropySolution μ v shearBasis (shearField singularProfile)
    0 singularInteraction σ T → μ 0 =ᵐ[base N 2] initial N 1 → Identifies μ ρ v w T

theorem evolution (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) : ∃ ρ w, Evolution (N := N) ρ w σ T := by
  have hi := finite hN (0 : Fin 1)
  obtain ⟨ρ,w,hu,hm,hs⟩ := nonuniform (1 : Fin 2) hN hT hσ (EuclideanSpace.basisFun (Fin 2) ℝ)
    (measurable N (0 : Fin 1)) hi.1.nonneg hi.1.mass (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi.2)
  have hz : Transverse (1 : Fin 2) shearBasis 0 0 :=
    ⟨NegSobolev.zero,DivergenceFreeKernel.zero,fun _ _ => rfl,zero_field _,
      ae_of_all _ fun x => by simp [fieldComponent]⟩
  have hp := (hs 0 0 hz).1
  rw [add_zero] at hp
  obtain ⟨hr,ht,hx,hv⟩ := hs _ _ shear_line
  exact ⟨ρ,w,hr,hp,ht,hu,hm,hx.equality,hv⟩

noncomputable def speed (i : Fin N) (x : Config N 2) := ‖shearField singularProfile (x i)‖

/-- This conclusion is independent of the choice of the original
weak solution and its exceptional time values. -/
structure Current (μ : ℝ → Config N 2 → ℝ) (T : ℝ) (i : Fin N) : Prop where
  initial_infinite : ¬ Integrable (fun x => shearField singularProfile (x i))
    (lawOfDensity (base N 2) (μ 0))
  finite : Integrable (fun z => shearField singularProfile (z.2 i)) (particleLaw (base N 2) μ T)
  slices : Tendsto (fun t => ∫ x, μ t x * speed i x ∂base N 2) (traceFilter T 0) atTop
  average : Tendsto (fun s => (∫ z, speed i z.2 ∂particleLaw (base N 2) μ s) / s) (𝓝[>] 0) atTop

theorem Current.of_law (hT : 0 < T) (hv : ParticleVersion μ ρ T)
    (hl : JointLimit ρ ρ T) (hp : ρ 0 =ᵐ[base N 2] initial N 1) (i : Fin N)
    (hj : Integrable (fun z => speed i z.2) (particleLaw (base N 2) ρ T)) :
    Current μ T i := by
  have hq : lawOfDensity (base N 2) (ρ 0) = lawOfDensity (base N 2) (initial N 1) :=
    withDensity_congr_ae (hp.fun_comp ENNReal.ofReal)
  have h₀ := no_moment i
  rw [← hq] at h₀
  have hm := shear_line.field.measurable.measurable
  have hx : Measurable (fun x : Config N 2 => shearField singularProfile (x i)) :=
    hm.comp (measurable_pi_apply i)
  have hi : ¬ Integrable (speed i) (lawOfDensity (base N 2) (ρ 0)) :=
    mt (integrable_norm_iff hx.aestronglyMeasurable).mp h₀
  have hn (x) : 0 ≤ speed i x := norm_nonneg _
  have hh : Measurable (speed i) := hx.norm
  refine ⟨?_,?_,hl.moment_limit hv hT (left_mem_Icc.mpr hT.le) hh hn hi hj,
    hl.moment_average hv hT hh hn hi hj⟩
  · have he : lawOfDensity (base N 2) (μ 0) = lawOfDensity (base N 2) (ρ 0) :=
      withDensity_congr_ae (hv.initial.fun_comp ENNReal.ofReal)
    rwa [he]
  · rw [hv.law le_rfl]
    have hb : Measurable (fun z : SpaceTime N 2 => shearField singularProfile (z.2 i)) :=
      hx.comp measurable_snd
    exact (integrable_norm_iff hb.aestronglyMeasurable).mp hj

theorem Evolution.current (h : Evolution ρ w σ T) (hT : 0 < T)
    (hv : ParticleVersion μ ρ T) (i : Fin N) : Current μ T i := by
  have hj := h.moments (fun x => ‖shearField singularProfile x‖)
    (by simpa only [shearField_norm] using singularProfile_cell_integrable.norm) i
  exact Current.of_law hT hv h.solution.limit h.solution.initial_law i hj

theorem Evolution.current_of_solution (h : Evolution ρ w σ T) (hT : 0 < T)
    (ha : CompactEntropySolution μ v shearBasis (shearField singularProfile) 0 singularInteraction σ T)
    (hi : μ 0 =ᵐ[base N 2] initial N 1) (i : Fin N) : Current μ T i :=
  h.current hT (h.unique μ v ha hi).version i

end Checks.InitialShear

end JabinWang
