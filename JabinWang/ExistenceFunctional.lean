import JabinWang.ExistenceObservable
import JabinWang.ExistenceEntropyLimit
import JabinWang.ExistenceActionLimit

/-!
# Convex lower semicontinuous constraints
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*}

/-- Only mixtures of strictly positive trial densities and weak limits
of those trials are used in the separation argument. -/
structure Functional (F : State μ J → ℝ) : Prop where
  mix : ∀ u v : Trial μ J, ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b), a + b = 1 →
    F (u.toState.mix v.toState ha hb) ≤ a * F u.toState + b * F v.toState
  lower : ∀ {l : Filter (Trial μ J)} {q : State μ J},
    Converges μ l Trial.toState q → Lower l (fun u => F u.toState) (F q)

variable {F G : State μ J → ℝ}

theorem Observable.functional (h : Observable F) : Functional F :=
  ⟨fun u v _ _ ha hb hab => (h.mix u v ha hb hab).le, fun hc => .of_tendsto (h.tendsto hc)⟩

namespace Functional

theorem add (h : Functional F) (k : Functional G) :
    Functional (fun u => F u + G u) := by
  refine ⟨fun u v _ _ ha hb he => ?_, fun hc => (h.lower hc).add (k.lower hc)⟩
  exact (add_le_add (h.mix u v ha hb he) (k.mix u v ha hb he)).trans_eq (by ring)

theorem sum (s : Finset ι) {A : ι → State μ J → ℝ} (h : ∀ i, Functional (A i)) :
    Functional (fun u => ∑ i ∈ s, A i u) := by
  refine ⟨fun u v _ _ ha hb he => ?_, fun hc => Lower.sum s fun i => (h i).lower hc⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (h i).mix u v ha hb he

theorem weighted_mix {a b : ℝ} {f g k r : Ω → ℝ} (hr : Weight μ r)
    (hf : Integrable f μ) (hg : Integrable g μ) (hk : Integrable k μ)
    (he : ∀ x, k x ≤ a * f x + b * g x) :
    (∫ x, k x * r x ∂μ) ≤ a * (∫ x, f x * r x ∂μ) + b * (∫ x, g x * r x ∂μ) := by
  rw [← Observable.pairing_mix hf hg hr.bounded]
  refine integral_mono_ae (hk.mul_of_top_left hr.bounded)
    (((hf.const_mul a).add (hg.const_mul b)).mul_of_top_left hr.bounded) ?_
  filter_upwards [hr.nonneg] with x hx
  exact mul_le_mul_of_nonneg_right (he x) hx

theorem entropy [IsFiniteMeasure μ] {r : Ω → ℝ} (hr : Weight μ r) :
    Functional (fun u : State μ J => ∫ x, u.H x * r x ∂μ) :=
  ⟨fun u v _ _ ha hb he => weighted_mix hr u.entropy v.entropy
    (u.mix v ha hb he).entropy (u.mix_entropy v ha hb he),
    fun hc => (entropy_minorants hc hr).lower⟩

theorem action (j : J) {r : Ω → ℝ} (hr : Weight μ r) :
    Functional (fun u : State μ J => ∫ x, u.I j x * r x ∂μ) :=
  ⟨fun u v _ _ ha hb he => weighted_mix hr (u.action j) (v.action j)
    ((u.mix v ha hb he).action j) (u.mix_action v ha hb j),
    fun hc => (action_minorants hc hr j).lower⟩

end Functional

end JabinWang.Existence
