import JabinWang.AbsolutePotential
import JabinWang.FunctionEstimate

/-!
# Bounded periodic interactions

Every bounded kernel has a divergence of negative order. For the
kernel itself the only additional requirement is zero mean. Absolute
values can always be centered, so ordinary pair integrals exist under
the finite entropy hypothesis for bounded components.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {d : ℕ} {k : Cell d → ℝ} {K : Fin d → Cell d → ℝ} {B : ℝ}

theorem functionKernel_div_mem (hm : ∀ i, Measurable (K i))
    (hp : ∀ i, ∀ a : Fin d → ℤ, Function.Periodic (K i) (fun l => (a l : ℝ)))
    (hB : 0 ≤ B) (hb : ∀ i x, |K i x| ≤ B) :
    NegSobolev (kernelDiv (functionKernel K)) :=
  ⟨B, hB, fun _ => K, fun _ _ _ => rfl,
    fun _ i => ⟨hm i, hp i, ae_of_all _ (hb i)⟩⟩

theorem functionKernel_mem (hm : ∀ i, Measurable (K i))
    (hp : ∀ i, ∀ a : Fin d → ℤ, Function.Periodic (K i) (fun l => (a l : ℝ)))
    (hB : 0 ≤ B) (hb : ∀ i x, |K i x| ≤ B)
    (hz : ∀ i, (∫ x, K i x ∂torusVolume d) = 0) :
    NegSobolev (functionKernel K) := by
  choose V hV hper hbound htest using fun i =>
    exists_periodic_primitive hB (hm i) (hp i) (hb i) (hz i)
  exact ⟨B, hB, V, htest, fun i j => ⟨hV i j, hper i j, ae_of_all _ (hbound i j)⟩⟩

theorem absolutePotential_of_bounded (hm : Measurable k)
    (hp : ∀ a : Fin d → ℤ, Function.Periodic k (fun l => (a l : ℝ)))
    (hb : ∀ x, |k x| ≤ B) : AbsolutePotential k := by
  let c := ∫ x, |k x| ∂torusVolume d
  let u := fun x => |k x| - c
  have hi : Integrable k (torusVolume d) :=
    Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  have hz : (∫ x, u x ∂torusVolume d) = 0 := by
    unfold u
    rw [integral_sub hi.abs (integrable_const _), integral_const,
      measureReal_univ_eq_one, one_smul, sub_self]
  have hu (x) : |u x| ≤ B + |c| :=
    (abs_sub _ _).trans (add_le_add_right ((abs_abs _).trans_le (hb x)) _)
  obtain ⟨V, hv, _, hbound, htest⟩ := exists_periodic_primitive
    ((abs_nonneg _).trans (hu 0)) (show Measurable u from hm.norm.sub_const c)
    (fun a x => by simp only [u, hp a x]) hu hz
  refine ⟨c, V, fun j => memLp_top_of_bound (hv j).aestronglyMeasurable _
    (ae_of_all _ (hbound j)), fun φ hφ => ?_⟩
  have ht := htest φ hφ
  simp only [u, sub_mul] at ht
  rw [integral_sub (hφ.integrable_mul_right hi.abs) (hφ.integrable.const_mul c),
    integral_const_mul] at ht
  linarith

theorem PeriodicTest.absolutePotential (h : PeriodicTest k) : AbsolutePotential k := by
  obtain ⟨_, hb⟩ := h.bounded
  exact absolutePotential_of_bounded h.1.continuous.measurable h.2 hb

/-- The ordinary coordinate divergence of a smooth vector field. -/
noncomputable def classicalDivergence (K : Fin d → Cell d → ℝ) (x : Cell d) : ℝ :=
  ∑ j, cellPartial j (K j) x

theorem classicalDivergence_test (hK : ∀ j, PeriodicTest (K j)) :
    PeriodicTest (classicalDivergence K) :=
  ⟨ContDiff.sum (s := univ) (f := fun j => cellPartial j (K j))
    (fun j _ => ((hK j).partial j).1),
    fun a x => sum_congr rfl fun j _ => ((hK j).partial j).2 a x⟩

/-- In the smooth case the two integration rules for K and div K agree
with Definition 1, including the sign of the divergence pairing. -/
theorem integrableKernel_of_smooth (hK : ∀ j, PeriodicTest (K j)) :
    IntegrableKernel K (classicalDivergence K) := by
  have hD := classicalDivergence_test hK
  refine ⟨fun j => (hK j).1.continuous.measurable, fun j => (hK j).2, fun j => (hK j).integrable,
    hD.1.continuous.measurable, hD.2, hD.integrable, fun φ hφ => ?_⟩
  simp only [classicalDivergence, sum_mul, kernelDiv, functionKernel]
  rw [integral_finset_sum _ (fun j _ => hφ.integrable_mul_right ((hK j).partial j).integrable)]
  simp only [fun j => (hK j).parts hφ j, sum_neg_distrib]

end JabinWang
