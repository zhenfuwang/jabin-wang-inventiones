import JabinWang.ShearCriterion
import Checks.Uniform.Singular
import Checks.FirstOrder

/-!
# A four-dimensional shear at the borderline of the trace obstruction
-/

namespace JabinWang

namespace Checks.ShearBoundary
open MeasureTheory Filter Set Shear
open scoped ENNReal Topology

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 4)

def basis := EuclideanSpace.basisFun (Fin 4) ℝ

def drift : Cell 4 → E := field (m := 3) basis (profile 1 (5 / 2))

def data (N : ℕ) := initial N 3 (5 / 2)

theorem divergence_free : BoundedDivergence drift 0 basis :=
  profile_divergence (m := 3) (by decide) (by norm_num) basis.orthonormal 1

theorem rough : ¬ FieldMultiplier drift basis ∧ ¬ AbsolutePotential (fun x => ‖drift x‖) :=
  profile_not_multiplier (m := 3) (by norm_num) (by norm_num) one_pos basis

theorem chaos :
    Tendsto (fun N => particleKL (torusVolume 4) (data N) (fun _ => 1)) atTop (𝓝 0) :=
  initial_chaos (m := 3) (b := 5 / 2) (by decide) (by norm_num) (by norm_num)

variable {N : ℕ} {T σ : ℝ} {κ : KernelDistribution 4}

theorem obstruction (hN : 0 < N) (hκ : Parallel (m := 3) κ) :
    FiniteEntropyDensity (base N 3) (data N) ∧ ExchangeableDensity (torusVolume 4) (data N) ∧
      NoFlow (m := 3) basis drift κ (data N) := by
  have hp := initial_finite (b := 5 / 2) (m := 3) hN (by decide) (by norm_num) (by norm_num)
  exact ⟨hp.1,symmetric _ _ _,no_flow hN (by decide : 0 < 3) (by norm_num : 0 ≤ (5:ℝ) / 2)
    (by norm_num) (by norm_num) (by norm_num) basis hκ
    (profile_measurable _ _ _) (profile_dominates _ one_pos _)⟩

/-- The same equation admits the uniform entropy solution on every
closed time interval. The constant reference meets the hypotheses of
Theorem 1. Changing the initial density alone prevents existence. -/
theorem same_system (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (hp : Parallel (m := 3) κ) :
    CompactFluxEquation κ drift (fun _ _ => 1) basis σ T ∧
    ClosedEntropySolution (N := N) (fun _ _ => 1) 0 basis drift 0 κ σ T ∧
    Theorem1 (N := N) (fun _ _ => 1) (fun _ _ => 1) basis drift 0 κ T σ σ 1 ∧
    ∀ ρ : ℝ → State N 3 → ℝ, ρ 0 =ᵐ[base N 3] data N →
      ¬ EntropySolution ρ basis drift 0 κ σ T := by
  have hr := uniform_reference 4 T
  have he := ((uniform_torusFlux hk divergence_free σ T).interior.spaceTime hT le_rfl
    hr (referenceExponent_mem 4) hk hd.div_mem basis.orthonormal divergence_free).compact
  have h := uniform_solenoidal_closed N hT hσ basis hk hd divergence_free
  exact ⟨he,h,theorem1_compact hN hT hσ le_rfl one_pos basis hk hd.div_mem divergence_free
    hr he ⟨0,h.toCompactEntropySolution⟩,
    fun _ hi => (obstruction hN hp).2.2.no_entropy hT hi⟩

theorem free (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) :
    Theorem1 (N := N) (fun _ _ => 1) (fun _ _ => 1) basis drift 0 0 T σ σ 1 ∧
    ∀ ρ : ℝ → State N 3 → ℝ, ρ 0 =ᵐ[base N 3] data N →
      ¬ EntropySolution ρ basis drift 0 0 σ T :=
  (same_system hN hT hσ NegSobolev.zero DivergenceFreeKernel.zero (parallel_zero 3)).2.2

end

end Checks.ShearBoundary

end JabinWang
