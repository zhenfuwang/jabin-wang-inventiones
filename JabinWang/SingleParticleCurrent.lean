import JabinWang.SingleParticleCell

/-!
# Time integrability for one-body tests
-/

namespace JabinWang

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace SingleParticle

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {F : Cell d → E} {f g : Cell d → ℝ}
  {ρ : ℝ → (Fin 1 → Cell d) → ℝ} {φ : ℝ × Cell d → ℝ}
  {σ T s : ℝ} {w : Fin 1 → ℝ × (Fin 1 → Cell d) → E}

/-- The particle current disintegrates into integrable spatial fluxes
without a pointwise or time-uniform spatial bound on the density. -/
theorem current (hp : ProbabilityData ρ T) (hc : ParticleCurrent ρ F T)
    (e : Fin d → E) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ j,
      Integrable (fun x => density ρ s x * ⟪F x,e j⟫) (torusVolume d) := by
  rw [ae_all_iff]
  intro j
  let G := fun z : ℝ × (Fin 1 → Cell d) => ⟪F (z.2 0), e j⟫
  have hG : Integrable G (particleLaw (jointVolume 1 d) ρ T) :=
    (hc 0).inner_const (𝕜 := ℝ) (e j)
  have hi := (hp.spacetime_integrable (g := G) le_rfl).mp hG
  have ha := hi.prod_right_ae
  rw [restrict_Ioc_eq_restrict_Icc] at ha
  filter_upwards [ha] with s hs
  have hv := (embed_preserving d).integrable_comp_of_integrable
    (g := fun y => ρ s y * G (s,y)) hs
  simpa only [Function.comp_def, G, density, embed] using hv

theorem scalar_term (hp : ProbabilityData ρ T) (hT : 0 ≤ T)
    (h : Test φ) :
    IntervalIntegrable (fun s => ∫ x, density ρ s x * deriv (fun q => φ (q,x)) s
      ∂torusVolume d) volume 0 T := by
  haveI := hp.spacetime_finite le_rfl
  have hi := ((RoughReference.Profile.time_test h).top (particleLaw_time (jointVolume 1 d) ρ T) 0).integrable le_top
  have ht := (hp.spacetime_integral (right_mem_Icc.mpr hT) hi).2
  simp only [integral, Function.comp_apply, timePosition, embed, h.time] at ht
  exact ht

theorem integrable_slice (hp : ProbabilityData ρ T) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), Integrable (density ρ s) (torusVolume d) := by
  filter_upwards [hp.probability] with s hs
  exact integrable_of_integral_eq_one (mass hs.2)

end SingleParticle

end JabinWang
