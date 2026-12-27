import JabinWang.ExistenceFunctional

/-!
# Entropy production with a bounded divergence potential

The external divergence multiplies the density. The interaction
divergence acts by integration by parts against the signed fields.
The normalization in the Fisher term is the actual diffusivity.
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*}

structure Production (μ : Measure Ω) (J : Type*) where
  σ : ℝ
  positive : 0 < σ
  f : Ω → ℝ
  U : J → Ω → ℝ
  divergence : MemLp f ∞ μ
  potential : ∀ j, MemLp (U j) ∞ μ

namespace Production

variable [Fintype J] (P : Production μ J)

noncomputable def value (v : State μ J) (x : Ω) :=
  v.p x * P.f x - (∑ j, v.w j x * P.U j x) + P.σ * ∑ j, v.I j x

noncomputable def cost (a A : Ω → ℝ) (v : State μ J) :=
  (∫ x, v.H x * a x ∂μ) + ((∫ x, v.p x * (P.f x * A x) ∂μ) -
    (∑ j, ∫ x, v.w j x * (P.U j x * A x) ∂μ) +
    (∑ j, ∫ x, v.I j x * (P.σ * A x) ∂μ))

theorem integrable {v : State μ J} (hv : v.FiniteCost) : Integrable (P.value v) μ := by
  have h₁ : Integrable (fun x => ∑ j, v.w j x * P.U j x) μ :=
    integrable_finset_sum _ fun j _ => (v.current j).mul_of_top_left (P.potential j)
  have h₂ : Integrable (fun x => ∑ j, v.I j x) μ :=
    integrable_finset_sum _ fun j _ => hv.action j
  exact ((v.mass.mul_of_top_left P.divergence).sub h₁).add (h₂.const_mul _)

theorem cost_eq {v : State μ J} (hv : v.FiniteCost) (a : Ω → ℝ)
    {A : Ω → ℝ} (hA : MemLp A ∞ μ) :
    P.cost a A v = (∫ x, v.H x * a x ∂μ) + ∫ x, P.value v x * A x ∂μ := by
  have hf : Integrable (fun x => v.p x * (P.f x * A x)) μ :=
    v.mass.mul_of_top_left (bounded_product P.divergence hA)
  have hu (j) (_ : j ∈ Finset.univ) :
      Integrable (fun x => v.w j x * (P.U j x * A x)) μ :=
    (v.current j).mul_of_top_left (bounded_product (P.potential j) hA)
  have hi (j) (_ : j ∈ Finset.univ) :
      Integrable (fun x => v.I j x * (P.σ * A x)) μ :=
    (hv.action j).mul_of_top_left (hA.const_mul _)
  unfold cost
  rw [← integral_finset_sum _ hu, ← integral_finset_sum _ hi,
    ← integral_sub hf (integrable_finset_sum _ hu),
    ← integral_add (hf.sub' (integrable_finset_sum _ hu)) (integrable_finset_sum _ hi)]
  refine congrArg (_ + ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [value, add_mul, sub_mul, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem functional [IsFiniteMeasure μ] {a A : Ω → ℝ} (ha : Weight μ a) (hA : Weight μ A) :
    Functional (P.cost a A) := by
  have hs : Weight μ (fun x => P.σ * A x) :=
    ⟨hA.measurable.const_mul _, hA.bounded.const_mul _,
      hA.nonneg.mono fun _ hx => mul_nonneg P.positive.le hx⟩
  exact (Functional.entropy ha).add
    (((Observable.density (bounded_product P.divergence hA.bounded)).sub
      (Observable.sum Finset.univ fun j =>
        Observable.current j (bounded_product (P.potential j) hA.bounded))).functional.add
        (Functional.sum Finset.univ fun j => Functional.action j hs))

end Production

end JabinWang.Existence
