import JabinWang.JFA.BallConditioning
import JabinWang.JFA.EmpiricalTail
import JabinWang.JFA.Walk

/-!
# The entropy price of conditioning a tensor law

An event of mass a costs exactly -log(a) in total relative entropy.
An exhaustion by bounded log-density sets allows the use of finite
absolute entropy estimates without assuming this of the initial law.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Split
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open Examples

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {q : Z → ℝ} {N : ℕ}

theorem conditioned_support [IsProbabilityMeasure m] {s : Set Z}
    (hs : MeasurableSet s) (hu : 0 < m s) :
    lawOfDensity m (conditioned m s) s = 1 := by
  have hp := conditioned_density hs hu
  haveI := hp.probability
  have h : ∀ᵐ z ∂lawOfDensity m (conditioned m s), z ∈ s := by
    filter_upwards [hp.positive_ae] with z hz
    exact Classical.byContradiction fun ha => hz.ne' (conditioned_zero m ha)
  exact (mem_ae_iff_prob_eq_one hs).mp h

theorem conditioned_integral [IsProbabilityMeasure m] {s : Set Z}
    (hs : MeasurableSet s) (hu : 0 < m s) :
    (∫ z, conditioned m s z * Real.log (conditioned m s z) ∂m) = -Real.log (m.real s) := by
  have he (z : Z) : conditioned m s z * Real.log (conditioned m s z) =
      conditioned m s z * (-Real.log (m.real s)) := by
    by_cases hz : z ∈ s <;> simp [conditioned,hz]
  simp_rw [he]
  rw [integral_mul_const,(conditioned_density hs hu).mass,one_mul]

/-- Exhaust an event by sets on which the log density is bounded. -/
theorem measure_le_of_log_bound {s : Set Z} (hs : MeasurableSet s) {B : ℝ≥0∞}
    (hq : Measurable q) (h : ∀ u ⊆ s, MeasurableSet u →
      (∃ C, ∀ z ∈ u, |Real.log (q z)| ≤ C) → m u ≤ B) : m s ≤ B := by
  let E (n : ℕ) := s ∩ {z | |Real.log (q z)| ≤ n}
  have he : Monotone E := fun _ _ h z hz =>
    ⟨hz.1,le_trans hz.2 (Nat.cast_le (α := ℝ) |>.mpr h)⟩
  have hu : s = ⋃ n, E n := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun _ => inter_subset_left)
    obtain ⟨n,hn⟩ := exists_nat_ge |Real.log (q z)|
    exact mem_iUnion.mpr ⟨n,hz,hn⟩
  conv_lhs => rw [hu,he.measure_iUnion]
  exact iSup_le fun n => h _ inter_subset_left
    (hs.inter (measurableSet_le hq.log.abs measurable_const)) ⟨n,fun _ hz => hz.2⟩

theorem entropy_on_event {s : Set Z} (hp : Density m q) (hs : MeasurableSet s)
    (hu : 0 < lawOfDensity m q s) (hb : ∃ C, ∀ z ∈ s, |Real.log (q z)| ≤ C) :
    Integrable (Split.boltz (q * conditioned (lawOfDensity m q) s)) m := by
  obtain ⟨C,hC⟩ := hb
  haveI := hp.probability
  let a := (lawOfDensity m q).real s
  let p := q * conditioned (lawOfDensity m q) s
  have hd : Density m p := density_product hp (conditioned_density hs hu)
  haveI := hd.probability
  refine (hd.weighted (fun z => Real.log (p z))).mp
    (Integrable.of_bound hd.measurable.log.aestronglyMeasurable (|C| + |Real.log a|) ?_)
  filter_upwards [hd.positive_ae] with z hz
  have hv : z ∈ s := by
    by_contra hn
    simp [p,conditioned,hn] at hz
  have he : p z = q z * a⁻¹ := by simp [p,a,conditioned,hv]
  rw [he] at hz ⊢
  rw [Real.log_mul (left_ne_zero_of_mul hz.ne') (right_ne_zero_of_mul hz.ne'),Real.log_inv,
    Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add ((hC z hv).trans (le_abs_self _)) (abs_neg _).le)

variable [SigmaFinite m]

/-- A supported initial density with exactly computed normalized entropy. -/
theorem conditional_tensor (hn : 0 < N) (hq : Density m q)
    {s : Set (Fin N → Z)} (hs : MeasurableSet s) (hu : 0 < iid (lawOfDensity m q) N s)
    (hb : ∃ C, ∀ z ∈ s, |Real.log (productDensity N q z)| ≤ C) :
    ∃ p, Density (iid m N) p ∧ Integrable (Split.boltz p) (iid m N) ∧
      lawOfDensity (iid m N) p s = 1 ∧ particleKL m p q ≠ ∞ ∧
      (particleKL m p q).toReal = -Real.log ((iid (lawOfDensity m q) N).real s) / N := by
  haveI := hq.probability
  let μ := iid (lawOfDensity m q) N
  let g := conditioned μ s
  have hg : Density μ g := conditioned_density hs hu
  have hg' : Density (lawOfDensity (iid m N) (productDensity N q)) g := by
    rw [hq.tensor_law]; exact hg
  refine ⟨reweight q g,density_product (hq.tensor N) hg',
    ?_,?_,?_⟩
  · have hi := entropy_on_event (hq.tensor N) hs (by rw [hq.tensor_law]; exact hu) hb
    rw [hq.tensor_law] at hi
    exact hi
  · rw [reweight_law hq hg.measurable]
    exact conditioned_support hs hu
  · rw [reweight_relative hq hg.measurable]
    obtain ⟨hf,he⟩ := unit_kl (μ := lawOfDensity m q) hn
      (finite_of_bound hg (conditioned_bound μ s))
    exact ⟨hf,he.trans (congrArg (· / (N:ℝ)) (conditioned_integral hs hu))⟩


end
end JabinWang.JFA
