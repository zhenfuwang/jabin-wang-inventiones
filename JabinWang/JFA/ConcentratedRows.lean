import JabinWang.JFA.RepeatedEvents
import JabinWang.JFA.EmpiricalLimit
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Rare deviations of empirical measures in phase space

Each particle row is a mixture of two product laws. With probability
1/(n+1) all particles are in a fixed closed set of reference mass
strictly less than one. This prevents almost sure convergence in the
weak topology when rows of different sizes are independent.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open ProbabilityTheory TopologicalSpace
variable {Z : Type*} [MeasurableSpace Z] {s : Set Z} {μ : Measure Z} {g : Z → ℝ}

def allIn (s : Set Z) (n : ℕ) : Set (Fin n → Z) := {x | ∀ i, x i ∈ s}

theorem measurable_allIn (hs : MeasurableSet s) (n : ℕ) : MeasurableSet (allIn s n) := by
  unfold allIn
  rw [show {x : Fin n → Z | ∀ i, x i ∈ s} = ⋂ i : Fin n, Function.eval i ⁻¹' s by
      ext x; simp]
  exact MeasurableSet.iInter fun i => hs.preimage (measurable_pi_apply i)

theorem rare_lower [IsProbabilityMeasure μ] (hg : Density μ g) (hs : MeasurableSet s)
    (hz : ∀ z ∉ s, g z = 0) (n : ℕ) :
    chance n ≤ (lawOfDensity (iid μ n) (rare g n)).real (allIn s n) := by
  have hp := rare_density hg n
  have hq := hg.tensor n
  haveI := hp.probability
  have hm := measurable_allIn hs n
  let F := (allIn s n).indicator (fun _ => (1 : ℝ))
  have hi : Integrable F (lawOfDensity (iid μ n) (rare g n)) :=
    (integrable_const _).indicator hm
  have he : (∫ z, F z ∂lawOfDensity (iid μ n) (rare g n)) =
      (lawOfDensity (iid μ n) (rare g n)).real (allIn s n) := by
    rw [integral_indicator_const _ hm,smul_eq_mul,mul_one]
  rw [← he,hp.integral]
  have hu : (∫ z, chance n * productDensity n g z ∂iid μ n) = chance n := by
    rw [integral_const_mul,hq.mass,mul_one]
  refine hu.symm.le.trans (integral_mono (hq.integrable.const_mul _) ((hp.weighted F).mp hi) ?_)
  intro z
  dsimp only
  by_cases h : z ∈ allIn s n
  · rw [show F z = 1 from indicator_of_mem h _,mul_one]
    exact le_add_of_nonneg_left (sub_nonneg.mpr (chance_mem n).2)
  · obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, z i ∈ s from h)
    have h0 : productDensity n g z = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi)
    rw [show F z = 0 from indicator_of_notMem h _,h0,mul_zero,mul_zero]

theorem empirical_allIn (hs : MeasurableSet s) {n : ℕ} (hn : 0 < n)
    {z : Fin n → Z} (hz : z ∈ allIn s n) : empiricalLaw z s = 1 := by
  rw [empiricalLaw,Measure.smul_apply,Measure.finset_sum_apply]
  simp [Measure.dirac_apply' _ hs,show ∀ i, z i ∈ s from hz,
    ENNReal.inv_mul_cancel (Nat.cast_pos.mpr hn).ne' (ENNReal.natCast_ne_top _)]

variable [TopologicalSpace Z] [BorelSpace Z] [PseudoMetrizableSpace Z]

theorem fails_on_closed (ν : ProbabilityMeasure Z)
    (hs : IsClosed s) (hu : (ν : Measure Z) s < 1)
    {x : ∀ n : ℕ, Fin n → Z} (hx : ∃ᶠ n in atTop, x n ∈ allIn s n) :
    ¬ Tendsto (fun n => sampleLaw ν n (x n)) atTop (𝓝 ν) := by
  intro ht
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hs
  obtain ⟨n,hn,hpos,hl⟩ := (hx.and_eventually ((eventually_gt_atTop 0).and
    (eventually_lt_of_limsup_lt (h.trans_lt hu)))).exists
  rw [sampleLaw_coe _ hpos,empirical_allIn hs.measurableSet hpos hn] at hl
  exact lt_irrefl _ hl

theorem rare_coupling (ν : ProbabilityMeasure Z)
    (hs : IsClosed s) (hu : (ν : Measure Z) s < 1)
    (hg : Density (ν : Measure Z) g) (hz : ∀ z ∉ s, g z = 0) :
    ∃ M : Measure (∀ n : ℕ, Fin n → Z), IsProbabilityMeasure M ∧
      iIndepFun (fun n : ℕ => (Function.eval n : (∀ i : ℕ, Fin i → Z) → Fin n → Z)) M ∧
      (∀ n, MeasurePreserving (Function.eval n) M
        (lawOfDensity (iid (ν : Measure Z) n) (rare g n))) ∧
      ∀ᵐ x ∂M, ¬ Tendsto (fun n => sampleLaw ν n (x n)) atTop (𝓝 ν) := by
  let m := fun n => lawOfDensity (iid (ν : Measure Z) n) (rare g n)
  letI : ∀ n, IsProbabilityMeasure (m n) := fun n => (rare_density hg n).probability
  refine ⟨Measure.infinitePi m,inferInstance,?_,measurePreserving_eval_infinitePi m,?_⟩
  · exact iIndepFun_infinitePi (μ := m) (X := fun _ => id) (fun _ => measurable_id)
  exact (repeated_rows m (measurable_allIn hs.measurableSet)
    (rare_lower hg hs.measurableSet hz)).mono fun _ => fails_on_closed ν hs hu

end
end JabinWang.JFA.Examples
