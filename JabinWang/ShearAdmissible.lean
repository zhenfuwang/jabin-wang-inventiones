import JabinWang.ShearHeatMeasure
import JabinWang.ShearWellPosed

/-!
# An initial-data criterion independent of any choice of heat solution
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}

variable {q : ℝ → State N m → ℝ}


theorem Admissible.congr {p' : State N m → ℝ} (h : Admissible p g σ T)
    (he : p =ᵐ[base N m] p') : Admissible p' g σ T := by
  intro i
  rw [← site_congr he i]
  exact h i

theorem Spectrum.representation (h : Spectrum ρ σ T) (hσ : 0 < σ) (i : Fin N) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), site i (ρ t) =
      lawOfDensity (torusVolume m) (fun y => heatDensity (site i (ρ 0)) σ (t,y)) := by
  have hc := h.coefficients i
  have hb := h.probability
  rw [← restrict_Ioc_eq_restrict_Icc] at hc hb
  haveI := site_probability h.initial.1 h.initial.2 i
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hc,hb] with t ht hv hp
  haveI := site_probability hp.1 hp.2 i
  have hg (n) : ‖coeff (site i (ρ t)) n‖ ≤ heatMultiplier (σ*t) n := by
    rw [hv,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ heatMultiplier (σ*t) n from (exp_pos _).le)]
    exact mul_le_of_le_one_right (exp_pos _).le (coeff_bound _)
  refine (reconstruct (site_mem (ρ t) i) (multiplier_summable m (mul_pos hσ ht.1)) hg).trans ?_
  refine congrArg (lawOfDensity (torusVolume m)) (funext fun y => ?_)
  simp only [reconstructed,series,heatDensity,heatTerm,hv]

theorem Spectrum.visit_eq (h : Spectrum ρ σ T) (hσ : 0 < σ) (i : Fin N) :
    visit ρ T i = heatMeasure (site i (ρ 0)) σ T := by
  haveI := site_probability h.initial.1 h.initial.2 i
  ext A hA
  rw [visit_apply h.measurable T i hA,heatMeasure_apply hσ T hA]
  exact lintegral_congr_ae ((h.representation hσ i).mono fun t ht =>
    congrArg (fun M : Measure (Cell m) => M A) ht)

theorem Spectrum.current_iff (h : Spectrum ρ σ T) (hσ : 0 < σ)
    (he : Orthonormal ℝ e) (hg : Measurable g) (h₀ : ρ 0 =ᵐ[base N m] p) :
    ParticleCurrent ρ (field e g) T ↔ Admissible p g σ T := by
  rw [visit_current _ _ he hg,Admissible]
  exact forall_congr' fun i => by rw [h.visit_eq hσ,site_congr h₀]

/-- The initial criterion is necessary even for a probability
solution of the weak equation alone. -/
theorem admissible_of_equation (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E) (ha : Parallel κ)
    (hg : Measurable g) (hi : Integrable g (torusVolume m))
    (hp : ProbabilityData ρ T) (h : CompactParticleEquation ρ e (field e g) κ σ T)
    (h₀ : ρ 0 =ᵐ[base N m] p) : Admissible p g σ T :=
  ((spectrum hT.le e.orthonormal ha hp h).current_iff hσ e.orthonormal hg h₀).mp
    (terminal_current hT hσ e ha hg hi hp h)

theorem lifted_iff {e₀ : OrthonormalBasis (Fin (m+1)) ℝ E} {θ : ℝ}
    (h : HeatFlow p ρ w e₀ θ σ T) (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (ha : Parallel κ)
    (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    Realizes p ρ w e₀ g κ θ σ T ↔ Admissible p g σ T := by
  refine ⟨fun hr => admissible_of_equation h.time h.positive e₀ ha hg hi
    hr.solution.toProbabilityData hr.solution.equation hr.solution.initial_law,fun hv => ?_⟩
  have hs := free_solution h
  have hc := spectrum h.time.le e₀.orthonormal (parallel_zero m) hs.toProbabilityData hs.equation
  exact realizes h hF hk hd ha
    ((hc.current_iff h.positive e₀.orthonormal hg hs.initial_law).mpr hv)

end

end Shear

end JabinWang
