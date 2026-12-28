import JabinWang.PeriodicCoordinateProfile
import JabinWang.PeriodicCoordinateTransfer
import JabinWang.PeriodicCoordinateSolution

/-!
# Automatic first moments for one retained direction
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

variable {μ ν : ℝ → Config N d → ℝ} {v : Fin N → SpaceTime N d → E}
  {G : Cell d → E} {f' : Cell d → ℝ} {θ : ℝ}

variable {A : (Config N d → ℝ) → Prop} {ξ : ℝ → Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d}

variable {e₀ : OrthonormalBasis (Fin d) ℝ E}

/-- For one retained direction the time-integrated one-site law
integrates every nonnegative integrable function of position. The test
need not itself have a bounded primitive in the full dimension. -/
theorem integrable_single (ht : 0 ≤ T) (he : Orthonormal ℝ e)
    (h : ParticleTestingData ρ w e F T) (hf : FisherData ρ w T)
    (hu : ∀ᵐ s ∂volume.restrict (Icc 0 T), UniformComplement (singleAxis j) (ρ s))
    (hm : Measurable u) (hi : Integrable u (torusVolume d)) (hp : ∀ x, 0 ≤ u x)
    (i : Fin N) : Integrable (fun z => u (z.2 i)) (particleLaw (base N d) ρ T) := by
  obtain ⟨k,hk,hi',hper,ha,hpair⟩ := coordinate_profile j hi
  have hx := measurePreserving_eval (fun _ : Fin N => torusVolume d) i
  exact integrable_of_projection (φ := fun x => u (x i)) (ψ := fun x => k (x i))
    h.measurable h.nonneg hu
    (hx.integrable_comp_of_integrable hi) (hm.comp hx.measurable) (fun _ => hp _)
    (hx.integrable_comp_of_integrable hi') (fun _ => coordinate_pair j hi hi' hpair i)
    (h.integrable_potential ht he hf hk hi' hper ha i)

theorem CoordinateSolution.integrable (h : CoordinateSolution (singleAxis j) p ρ w e₀ H K θ σ T)
    (hi : Integrable u (torusVolume d)) (i : Fin N) :
    Integrable (fun z => u (z.2 i)) (particleLaw (base N d) ρ T) := by
  let g := hi.1.mk u
  have hm : Measurable g := hi.1.stronglyMeasurable_mk.measurable
  have hv := h.solution.testing h.positive e₀.orthonormal h.resolved.selected.finite
    h.solution.nonneg h.solution.mass
  have hf := (h.solution.nine T (right_mem_Icc.mpr h.time.le)).1.fisher
  have ha := integrable_single (u := fun x => ‖g x‖) (j := j) h.time.le e₀.orthonormal hv hf
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hs => h.uniform hs)
    hm.norm (hi.congr hi.1.ae_eq_mk).norm (fun _ => norm_nonneg _) i
  have hg : Integrable (fun z => g (z.2 i)) (particleLaw (base N d) ρ T) :=
    (integrable_norm_iff (hm.comp (show Measurable (fun z : SpaceTime N d => z.2 i)
      by fun_prop)).aestronglyMeasurable).mp ha
  exact hg.congr (particleLaw_spatial_ae (P := fun x => g x = u x) ρ T i hi.1.ae_eq_mk.symm)

theorem CoordinateSolution.current (h : CoordinateSolution (singleAxis j) p ρ w e₀ H K θ σ T)
    (hG : BoundedDivergence G f e₀) : ParticleCurrent ρ G T := by
  have hn := norm_le_sum_abs_inner_of_expansion e₀.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e₀.sum_repr' v).symm)
  have hi := hG.distributional.tests.integrable_norm measurable_id hG.measurable hn
  intro i
  have hm := hG.measurable.comp_measurable (show Measurable (fun z : SpaceTime N d => z.2 i)
    by fun_prop)
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp (h.integrable hi i)

end PeriodicFlow

end JabinWang
