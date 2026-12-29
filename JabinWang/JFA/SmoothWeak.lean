import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Smooth tests for weak convergence of probability measures

A compact set inside an open set can be sandwiched by a smooth function
of compact support between the two indicators. Inner regularity and the
open-set criterion then give the full weak topology.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

open Metric
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : ProbabilityMeasure E} {u : ℕ → ProbabilityMeasure E}

theorem smooth_sandwich {K G : Set E} (hK : IsCompact K) (hG : IsOpen G) (h : K ⊆ G) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ μ : ProbabilityMeasure E,
        (μ : Measure E) K ≤ ENNReal.ofReal (∫ z, φ z ∂(μ : Measure E)) ∧
        ENNReal.ofReal (∫ z, φ z ∂(μ : Measure E)) ≤ (μ : Measure E) G := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨φ,hd,hr,hs,he⟩ := exists_msmooth_support_eq_eq_one_iff 𝓘(ℝ,E)
    (hG.inter isOpen_ball) hK.isClosed (subset_inter h hR)
  have hc : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) R)
    rw [hs]
    exact inter_subset_right.trans ball_subset_closedBall
  refine ⟨φ,hd.contDiff,hc,fun μ => ?_⟩
  let m : Measure E := μ
  haveI : IsProbabilityMeasure m := μ.property
  have hb (x : E) : φ x ∈ Icc (0:ℝ) 1 := hr (mem_range_self x)
  have hi : Integrable φ m := hd.continuous.integrable_of_hasCompactSupport hc
  have hv {A : Set E} (hm : MeasurableSet A) :
      ENNReal.ofReal (∫ x, A.indicator (fun _ => (1:ℝ)) x ∂m) = m A := by
    rw [integral_indicator_const _ hm,smul_eq_mul,mul_one,ofReal_measureReal]
  refine ⟨(hv hK.measurableSet).symm.le.trans (ENNReal.ofReal_le_ofReal ?_),
    (ENNReal.ofReal_le_ofReal ?_).trans_eq (hv hG.measurableSet)⟩
  · refine integral_mono ((integrable_const _).indicator hK.measurableSet) hi fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx,(he x).mp hx]
    rw [indicator_of_notMem hx]
    exact (hb x).1
  · refine integral_mono hi ((integrable_const _).indicator hG.measurableSet) fun x => ?_
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx]
      exact (hb x).2
    rw [indicator_of_notMem hx]
    exact le_of_eq (not_ne_iff.mp fun h' => hx ((hs ▸
      (show x ∈ Function.support φ from h') : x ∈ G ∩ ball 0 R).1))

theorem weak_of_smooth (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Tendsto (fun n => ∫ z, φ z ∂(u n : Measure E)) atTop (𝓝 (∫ z, φ z ∂(ν : Measure E)))) :
    Tendsto u atTop (𝓝 ν) := by
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  have hc : ENNReal.ofNNReal (liminf (fun n => u n G) atTop) =
      liminf (ENNReal.ofNNReal ∘ fun n => u n G) atTop := by
    refine Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono (u · G)
      ENNReal.continuous_coe.continuousAt ?_ ⟨0,by simp⟩
    exact IsBoundedUnder.isCoboundedUnder_ge ⟨1,by simp⟩
  apply ENNReal.coe_le_coe.mp
  simp only [hc,Function.comp_def,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [hG.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hsub => iSup_le fun hK => ?_
  obtain ⟨φ,hd,hc,hs⟩ := smooth_sandwich hK hG hsub
  exact (hs ν).1.trans ((ENNReal.tendsto_ofReal (h φ hd hc)).liminf_eq.symm.le.trans
    (liminf_le_liminf (Eventually.of_forall fun n => (hs (u n)).2)))

omit [FiniteDimensional ℝ E] in
theorem smooth_of_weak (h : Tendsto u atTop (𝓝 ν))
    {φ : E → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => ∫ z, φ z ∂(u n : Measure E)) atTop (𝓝 (∫ z, φ z ∂(ν : Measure E))) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd.continuous
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.ofNormedAddCommGroup φ hd.continuous C hC)


end
end JabinWang.JFA
