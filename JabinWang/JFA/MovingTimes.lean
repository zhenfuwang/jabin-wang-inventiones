import JabinWang.JFA.ObservableTime
import JabinWang.JFA.SmoothWeak
import JabinWang.JFA.EmpiricalWeak
import JabinWang.JFA.WeakContinuity

/-!
# Weak empirical convergence along any converging times

Use a dense sequence of times for the probability-one event. After
fixing a sample in that event the argument is deterministic, with no
further exceptional sets depending on time or on the smooth test.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

open scoped ContDiff

variable {T t : ℝ} {r : ℕ → Icc 0 T} {s : ℕ → ℝ}

theorem along_dense_times {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {C : ℝ}
    (hr : DenseRange r) (hv : ContinuousOn v (Icc 0 T))
    (hl : ∀ᶠ n in atTop, ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist (u n x) (u n y) ≤ C * dist x y)
    (hu : ∀ i, Tendsto (fun n => u n (r i)) atTop (𝓝 (v (r i))))
    (ht : t ∈ Icc 0 T) (hs : ∀ᶠ n in atTop, s n ∈ Icc 0 T) (hm : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => u n (s n)) atTop (𝓝 (v t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let G (x : Icc 0 T) := C * dist t (x:ℝ) + dist (v x) (v t)
  have hg : Continuous G := (continuous_const.mul (continuous_const.dist
    continuous_subtype_val)).add (hv.restrict.dist continuous_const)
  have h0 : G ⟨t,ht⟩ < ε := by simpa [G] using hε
  obtain ⟨i,hi⟩ := hr.exists_mem_open (isOpen_lt hg continuous_const) ⟨⟨t,ht⟩,h0⟩
  have h1 := (hm.dist (tendsto_const_nhds (x := (r i : ℝ)))).const_mul C
  have h2 := (hu i).dist (tendsto_const_nhds (x := v t))
  have he := (h1.add h2).eventually (gt_mem_nhds (show G (r i) < ε from hi))
  filter_upwards [hl,hs,he] with n hn hn' he'
  exact (dist_triangle _ (u n (r i)) _).trans_lt
    ((add_le_add (hn _ hn' _ (r i).property) le_rfl).trans_lt he')

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {K : V → V → V} {M : ℝ} {q : ℝ → Phase V → ℝ} {m : Measure (Phase V)}
    {z : ∀ n : ℕ, ℝ → Fin n → Phase V}

theorem empirical_moving (hK : BoundedForce K M)
    (hp : ∀ᶠ n in atTop, ParticleODE K (z n) T)
    (hq : DensityPath m q T) (hc : TestContinuity m q T) (hr : DenseRange r)
    (hd : ∀ i, let ν := (hq.density _ (r i).property).asProbability
      Tendsto (fun n => sampleLaw ν n (z n (r i))) atTop (𝓝 ν))
    (ht : t ∈ Icc 0 T) (hs : ∀ᶠ n in atTop, s n ∈ Icc 0 T) (hm : Tendsto s atTop (𝓝 t)) :
    let ν := (hq.density t ht).asProbability
    Tendsto (fun n => sampleLaw ν n (z n (s n))) atTop (𝓝 ν) := by
  intro ν
  apply weak_of_smooth
  intro φ hφ hcomp
  obtain ⟨C,_,hu⟩ := test_speed hK.nonneg hφ hcomp
  let u (n : ℕ) (x : ℝ) := ∫ y, φ y ∂empiricalLaw (z n x)
  have hl : ∀ᶠ n in atTop, ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
      dist (u n x) (u n y) ≤ C * dist x y := by
    filter_upwards [hp,eventually_gt_atTop 0] with n hn hn' x hx y hy
    exact hn.empirical_lip hn' hK hφ hcomp hu hy hx
  have hh (i : ℕ) : Tendsto (fun n => u n (r i)) atTop
      (𝓝 (∫ y, φ y ∂laws m q (r i))) := by
    refine (smooth_of_weak (hd i) hφ hcomp).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sampleLaw_coe _ hn]
  refine (along_dense_times hr (hc _ hφ hcomp) hl hh ht hs hm).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sampleLaw_coe _ hn]


end
end JabinWang.JFA
