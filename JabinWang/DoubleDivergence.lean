import JabinWang.KernelReduction
import JabinWang.WeakTesting

/-!
# Testing the divergence-free part of the kernel

In Section 2.6 the singular part is the divergence of a bounded matrix
and has zero divergence. Its weak formulation tests the matrix against
Hessians of admissible scalar functions. We extend this identity to the
reference Hessian by entrywise L¹ approximation, before centering the rows.
-/

namespace JabinWang
open MeasureTheory Finset Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {d m : ℕ} {K G A : ℝ}

/-- Distributional double divergence zero in the first variable, for
each fixed value of the second variable. The admissible class and its
second derivatives are given independently of the reference density. -/
def DoubleDivergenceFree {T : Type*} (ν : Measure X) (V : Fin m → X → X → ℝ)
    (admissible : T → Prop) (hessian : T → Fin m → X → ℝ) : Prop :=
  ∀ y φ, admissible φ → (∫ x, ∑ k, V k x y * hessian φ k x ∂ν) = 0

/-- The testing identity is stable under strong L¹ convergence of the
Hessian. The bounded potential need not have any pointwise derivative. -/
theorem DoubleDivergenceFree.column {T : Type*} {V : Fin m → X → X → ℝ}
    {admissible : T → Prop} {hessian : T → Fin m → X → ℝ}
    {H : Fin m → X → ℝ} {φ : ℕ → T}
    (h : DoubleDivergenceFree ν V admissible hessian)
    (hm : ∀ k, Measurable (Function.uncurry (V k))) (hb : ∀ k x y, |V k x y| ≤ K)
    (hφ : ∀ n, admissible (φ n))
    (hH : ∀ k, LpApproximation ν 1 (fun n => hessian (φ n) k) (H k)) (y : X) :
    (∫ x, ∑ k, V k x y * H k x ∂ν) = 0 := by
  have hv (k : Fin m) : MemLp (fun x => V k x y) ∞ ν := by
    refine memLp_top_of_bound (hm k).of_uncurry_right.aestronglyMeasurable K ?_
    exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb k x y
  have ha (k : Fin m) := (hH k).smul_of_bounded (hv k)
  have hi (k : Fin m) (_ : k ∈ univ) : Integrable (fun x => V k x y * H k x) ν :=
    memLp_one_iff_integrable.mp (ha k).limit
  rw [integral_finset_sum univ hi]
  have hlim := tendsto_finset_sum univ fun k _ => (ha k).integral
  refine tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds ?_
  refine Eventually.of_forall fun n => ?_
  have hj (k : Fin m) (_ : k ∈ univ) :
      Integrable (fun x => V k x y * hessian (φ n) k x) ν :=
    memLp_one_iff_integrable.mp ((ha k).terms n)
  exact (integral_finset_sum univ hj).symm.trans (h y (φ n) (hφ n))

/-- Supply the field bounds for Theorem 1 using only the distributional
equation on the test class and an approximation of the reference Hessian. -/
theorem InteractionFields.Bounds.of_double_divergence {P : InteractionFields X d}
    {T : Type*} {admissible : T → Prop} {hessian : T → Fin (d * d) → X → ℝ} {φ : ℕ → T}
    (hm : ∀ k, Measurable (Function.uncurry (P.V k))) (hb : ∀ k x y, |P.V k x y| ≤ K)
    (hu : ∀ k, Measurable (Function.uncurry (P.U k))) (hu' : ∀ k x y, |P.U k x y| ≤ K)
    (hg : ∀ i x, |P.grad i x| ≤ G) (hH : ∀ k, Measurable (P.hess k))
    (hA : LpGrowth ν (fun x => ∑ k, |P.hess k x|) A)
    (hdiv : DoubleDivergenceFree ν P.V admissible hessian)
    (hφ : ∀ n, admissible (φ n))
    (hconv : ∀ k, LpApproximation ν 1 (fun n => hessian (φ n) k) (P.hess k)) :
    P.Bounds ν K G A :=
  ⟨hm, hb, hu, hu', hg, hH, hA, hdiv.column hm hb hφ hconv⟩

end JabinWang
