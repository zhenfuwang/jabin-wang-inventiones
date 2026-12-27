import Checks.VortexComparison
import JabinWang.Remark6Log

/-!
# Equal diffusivity with a weak score and a counterexample at a zero

The nonsmooth vortex reference satisfies the weighted hypotheses.
The smooth density 1 - cos on a circle coordinate has a zero, which
precludes any finite linear growth constant for its score moments.
-/

namespace JabinWang.Checks
open MeasureTheory Real FirstOrder Inviscid

namespace VortexWave
open VortexHeat

theorem log_moments : ∃ G, 0 ≤ G ∧ LogGradientSlice profile G := by
  let v := fun x => log (profile x)
  obtain ⟨K,hK⟩ := log_lip.2
  letI : IsProbabilityMeasure (law profile) :=
    lawOfDensity_probability (ae_of_all _ fun x => (positive x).le) mass
  have hm : Measurable (gradientSize v) :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_fderiv_apply_const ℝ v (Pi.single j 1)).abs
  refine ⟨(2 : ℕ) * (K : ℝ), by positivity, _, log_lip.w11,
    LpGrowth.of_bound hm (by positivity) ?_⟩
  intro x
  change |gradientSize v x| ≤ (2 : ℕ) * (K : ℝ)
  rw [abs_of_nonneg (gradientSize_nonneg v x)]
  simpa [gradientSize, v] using Finset.sum_le_sum (s := Finset.univ)
    fun j _ => lipschitz_partial_bound hK j x

theorem equal_comparison :
    ∃ U, 0 < U ∧ ∀ t, 0 < t → ∀ N : ℕ, 0 < N →
      EqualEstimate (N := N) (fun _ _ => 1) (fun _ => profile) U 1 t := by
  obtain ⟨B,hB,hw⟩ := lip.slice
  obtain ⟨G,hG,hg⟩ := log_moments
  obtain ⟨M,hM,hs⟩ := hessian
  refine ⟨_, weightedCoefficient_pos 2 B M hG, ?_⟩
  intro t ht N hN
  have hr : W1Reference (fun _ => profile) t 0 B B :=
    ⟨(profile_c1.continuous.comp continuous_snd).measurable, periodic, mass,
      ae_of_all _ fun _ => ae_of_all _ fun x => (positive x).le, ae_of_all _ fun _ => hw, hB, hB⟩
  have he := functionFlux_congr (equation ht.le) exceptional_ae
  have hu := remark6_log (EuclideanSpace.basisFun (Fin 2) ℝ) (by decide) ht le_rfl hG hM
    (zero_field _) exceptional_kernel hr he (ae_of_all _ fun _ => hg)
    (ae_of_all _ fun _ => hs) N hN _ _ (exceptional_particle N ht)
  simpa only [add_zero] using hu

end VortexWave

noncomputable def vanishingMode (x : Cell 2) := 1 + repulsiveCosine 1 x

theorem vanishingMode_test : PeriodicTest vanishingMode :=
  ⟨contDiff_const.add (repulsive_pair 1).test.1,
    fun b x => congrArg (1 + ·) ((repulsive_pair 1).test.2 b x)⟩

theorem vanishingMode_mass : (∫ x, vanishingMode x ∂torusVolume 2) = 1 := by
  unfold vanishingMode
  rw [integral_add (integrable_const _) (repulsive_pair 1).test.integrable,
    repulsive_mean]
  simp

theorem vanishingMode_nonneg (x : Cell 2) : 0 ≤ vanishingMode x := by
  rw [vanishingMode, repulsiveCosine, Pi.neg_apply, cosinePotential, ← sub_eq_add_neg]
  exact sub_nonneg.mpr (cos_le_one _)

theorem vanishingMode_no_growth (M : ℝ) (hM : 0 ≤ M) :
    ¬ WeightedScoreSlice vanishingMode M := by
  intro hg
  have hp : CellLipschitz vanishingMode := .of_c1
    (vanishingMode_test.1.of_le (by simp)) vanishingMode_test.2
  have h := hg.lower hp (ae_eq_refl _) vanishingMode_nonneg vanishingMode_mass hM 0
  have hz : vanishingMode 0 = 0 := by simp [vanishingMode, repulsiveCosine, cosinePotential]
  exact (densityFloor_pos _ _).not_ge (h.trans_eq hz)

end JabinWang.Checks
