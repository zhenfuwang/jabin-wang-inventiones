import JabinWang.TaylorGreenDensity
import JabinWang.FluidEstimator
import JabinWang.Theorem1Interior

/-!
# Explicit finite-particle estimates for the Taylor–Green vortex
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def entropyConstant (σ T : ℝ) :=
  Real.exp (FirstOrder.quadraticGrowth (functionKernel (biot circulation)) σ (1/2)
    (FirstOrder.size (density σ) T) * T) - 1

def errorConstant (σ T : ℝ) :=
  4 * (entropyConstant σ T + Real.log (Real.sqrt 2)) / scale ^ 2

theorem entropyConstant_nonneg (hσ : 0 < σ) (hT : 0 ≤ T) :
    0 ≤ entropyConstant σ T :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (FirstOrder.quadraticGrowth_nonneg _ hσ _ _) hT))

theorem restoration (σ t : ℝ) :
    restore scale 1 (density σ) t = fun x => vorticity σ (t,x) := by
  funext x
  simp only [restore, density, affine, add_sub_cancel_right, Function.curry,
    mul_div_cancel_left₀ _ scale_pos.ne']

theorem particle_kernel : 1 / scale = circulation := by simp [scale]

/-- The same particle law realizes all estimates. There is no unknown
reference representative in the bounds. -/
structure Approximation (ρ : ℝ → (Fin N → Cell 2) → ℝ) (e : Fin 2 → E) (σ T : ℝ) : Prop where
  solution : ∃ w, FunctionEntropySolution ρ w e 0 0 (biot circulation) 0 σ T
  initial : ρ 0 =ᵐ[Measure.pi fun _ => torusVolume 2] productDensity N (density σ 0)
  entropy : intervalKL ρ (density σ) T ≤ ENNReal.ofReal (entropyConstant σ T / N)
  marginal : ∀ m, 0 < m → intervalMarginalError m ρ (density σ) T ≤
    ENNReal.ofReal (Real.sqrt (2 * m * entropyConstant σ T) / Real.sqrt N)
  observations : ∀ t ∈ Icc 0 T, ∀ ψ : Cell 2 → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
    vorticityMSE scale 1 (ρ t) (fun x => vorticity σ (t,x)) ψ ≤ errorConstant σ T / N ∧
    ∀ i, velocityMSE scale (ρ t) (velocity σ) t i ψ ≤ probeBound i ^ 2 * errorConstant σ T / N

private theorem mse {v : ℝ → Cell 2 → ℝ} {ρ : ℝ → (Fin N → Cell 2) → ℝ}
    (hv : TraceReference v T (1/2)) (he : EqOn v (density σ) (Icc 0 T))
    (hc : 0 ≤ entropyConstant σ T)
    (h : intervalEmpiricalRisk ρ v T ≤
      ENNReal.ofReal (4 * (entropyConstant σ T + Real.log (Real.sqrt 2)) / N))
    (ht : t ∈ Icc 0 T) {ψ : Cell 2 → ℝ} (hm : Measurable ψ) (hb : ∀ x, |ψ x| ≤ 1) :
    vorticityMSE scale 1 (ρ t) (fun x => vorticity σ (t,x)) ψ ≤ errorConstant σ T / N := by
  have hl := Real.log_nonneg (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))
  have hx : empiricalRisk (torusVolume 2) (ρ t) (v t) ≤ intervalEmpiricalRisk ρ v T :=
    le_iSup₂_of_le t ht le_rfl
  have hle : empiricalMSE (torusVolume 2) (ρ t) (v t) ψ ≤
      4 * (entropyConstant σ T + Real.log (Real.sqrt 2)) / N :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((empiricalMSE_le_risk hm hb).trans (hx.trans h))
  have hr : restore scale 1 v t = fun x => vorticity σ (t,x) := by
    rw [← restoration σ t]
    funext x
    rw [restore, restore, he ht]
  rw [← hr, vorticityMSE_eq _ hv ht hm hb, errorConstant, div_right_comm]
  exact div_le_div_of_nonneg_right hle (sq_nonneg _)

/-- From positive viscosity alone, construct particle solutions with
product initial law, estimate every marginal and both observables, and
obtain convergence along every sublinear sequence of marginal orders. -/
theorem particles (hT : 0 < T) (hσ : 0 < σ) (e : OrthonormalBasis (Fin 2) ℝ E) :
    ∃ ρ : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ,
      (∀ N, 0 < N → Approximation (ρ N) e σ T) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
        Tendsto (fun N => intervalMarginalError (m N) (ρ N) (density σ) T) atTop (𝓝 0) := by
  have hr := reference hσ.le T
  obtain ⟨v,ρ,h,hu,hl⟩ := corollary1_vorticity hT hσ (by norm_num : (0 : ℝ) < 1/2) e
    (hr.regularity hT.le) (density_equation σ hT)
  have he : EqOn v (density σ) (Icc 0 T) :=
    h.toTraceReference.eq_of_continuous hT hr.smooth.continuous.continuousOn h.agree
  have heq (N m : ℕ) : intervalMarginalError m (ρ N) (density σ) T =
      intervalMarginalError m (ρ N) v T := by
    unfold intervalMarginalError
    exact iSup_congr fun s => iSup_congr fun hs => by rw [he hs]
  refine ⟨ρ, fun N hN => ?_, fun m hm hr' => ?_⟩
  · obtain ⟨w,hw⟩ := h.solution N hN
    obtain ⟨hs,hk,hg⟩ := hu N hN
    refine ⟨hs, hw.initial_law, ?_, fun m hm => (heq N m).trans_le (hg m hm), ?_⟩
    · apply iSup₂_le
      intro s hs'
      rw [← he hs']
      exact (particleKL_le_intervalKL hs').trans hk
    intro s hs' ψ hm hb
    have hc := entropyConstant_nonneg hσ hT.le
    have hobs := h.toSelectedFamily.empirical_rate hN hc hk
    refine ⟨mse h.toTraceReference he hc hobs hs' hm hb, fun i => ?_⟩
    rw [(equation5 σ T).velocityMSE_eq (velocity_smooth σ) (mean_velocity σ s) hs' _ _ i hm hb,
      curl_velocity, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (mse h.toTraceReference he hc hobs hs'
      (probe_measurable i hm) (probe_bound i hb)) (sq_nonneg _)
  simpa only [heq] using hl m hm hr'

end

end TaylorGreen

end JabinWang
