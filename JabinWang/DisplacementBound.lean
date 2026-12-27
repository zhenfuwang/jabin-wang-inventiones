import JabinWang.FrobeniusSize
import JabinWang.DisplacementTest

/-!
# Bounds on weighted singular pairings

Use a potential before taking the infimum. The bound needs only the
Euclidean length of the relative derivative. It is valid for a
single scalar distribution or for any unit contraction of a kernel.
-/

namespace JabinWang
open MeasureTheory Finset Filter
open scoped Topology

variable {d : ℕ} {ι : Type*} [Fintype ι] {A : CellAction d ι}
  {V : ι → Fin d → Cell d → ℝ} {B : ℝ} {u : ι → ℝ}

theorem FrobeniusPotential.contraction (h : FrobeniusPotential A V B)
    (hu : ∑ a, u a ^ 2 ≤ 1) (x : Cell d) {g : Fin d → ℝ} {L : ℝ}
    (hl : 0 ≤ L) (hg : ∑ j, g j ^ 2 ≤ L ^ 2) :
    |∑ a, ∑ j, u a * (g j * V a j x)| ≤ B * L := by
  refine le_of_sq_le_sq ?_ (mul_nonneg h.nonneg hl)
  have hc := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ)
    (fun z : ι × Fin d => u z.1 * g z.2) (fun z => V z.1 z.2 x)
  simp only [sum_product, mul_assoc] at hc
  have he : (∑ a, ∑ j, (u a * g j) ^ 2) = (∑ a, u a ^ 2) * ∑ j, g j ^ 2 := by
    rw [sum_mul]
    simp only [mul_pow, mul_sum]
  rw [he] at hc
  rw [sq_abs, mul_comm B L, mul_pow]
  have hh := (mul_le_of_le_one_left (sum_nonneg fun j _ => sq_nonneg (g j)) hu).trans hg
  exact hc.trans (mul_le_mul hh (h.bound x)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Cell d} {b : Ω → ℝ} {H : Fin d → Ω → ℝ}
  {p : Cell d → ℝ} {G : Fin d → Cell d → ℝ} {L : Ω → ℝ}

theorem DisplacementTest.potential (h : DisplacementTest μ X b H p G)
    (hv : FrobeniusPotential A V B) (a : ι) :
    sobolevAction A a p = -(∑ j, ∫ z, H j z * V a j (X z) ∂μ) := by
  have hm (j) := (h.grad_density j).smooth_pair h.position (h.derivative j)
    (hv.measurable a j) (hv.periodic a j) (hv.entry a j)
  apply Tendsto.limUnder_eq
  refine (tendsto_finset_sum univ fun j _ => hm j).neg.congr' (Eventually.of_forall fun n => ?_)
  simp only [hv.action a _ (h.test n), h.test_grad]

theorem DisplacementTest.contraction (h : DisplacementTest μ X b H p G)
    (ha : NegSobolev A) (hu : ∑ a, u a ^ 2 ≤ 1)
    (hi : Integrable L μ) (hl : ∀ᵐ z ∂μ, 0 ≤ L z ∧ ∑ j, H j z ^ 2 ≤ L z ^ 2) :
    |∑ a, u a * sobolevAction A a p| ≤ frobeniusNegativeNorm A * ∫ z, L z ∂μ := by
  let C := |∑ a, u a * sobolevAction A a p|
  have hz : frobeniusNegativeNorm A ∈ closure {B | FrobeniusSize A B} :=
    csInf_mem_closure ha.frobenius ⟨0, fun _ hb => hb.choose_spec.nonneg⟩
  refine closure_minimal (s := {B | FrobeniusSize A B}) (t := {B | C ≤ B * ∫ z, L z ∂μ})
    ?_ (isClosed_le continuous_const (continuous_id.mul continuous_const)) hz
  rintro B ⟨V, hv⟩
  have hm (a j) : Integrable (fun z => u a * (H j z * V a j (X z))) μ :=
    ((h.derivative j).mul_of_top_left (memLp_top_of_bound
      ((hv.measurable a j).comp h.position).aestronglyMeasurable B
      (ae_of_all _ fun z => hv.entry a j (X z)))).const_mul _
  change |∑ a, u a * sobolevAction A a p| ≤ B * ∫ z, L z ∂μ
  simp only [h.potential hv, mul_neg, sum_neg_distrib, abs_neg, mul_sum, ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  simp_rw [← integral_finset_sum _ (fun j _ => hm _ j)]
  rw [← integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun j _ => hm a j))]
  exact norm_integral_le_of_norm_le (hi.const_mul B)
    (hl.mono fun z hz => hv.contraction hu (X z) hz.1 hz.2)

theorem DisplacementTest.scalar_bound {D : CellAction d Unit}
    (h : DisplacementTest μ X b H p G) (ha : NegSobolev D)
    (hi : Integrable L μ) (hl : ∀ᵐ z ∂μ, 0 ≤ L z ∧ ∑ j, H j z ^ 2 ≤ L z ^ 2) :
    |sobolevAction D () p| ≤ frobeniusNegativeNorm D * ∫ z, L z ∂μ := by
  simpa using h.contraction ha (u := fun _ => 1) (by simp) hi hl

end JabinWang
