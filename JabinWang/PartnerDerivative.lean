import JabinWang.EmpiricalTransfer
import JabinWang.PairAction

/-!
# Testing a displacement in the second particle variable
-/

namespace JabinWang

open MeasureTheory Filter Set FirstOrder
open Finset
open scoped RealInnerProductSpace Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u : Fin N → ℝ × (Fin N → Cell d) → E}
  {μ : Measure (ℝ × (Fin N → Cell d))} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {K B G c : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}

/-- A one-particle factor is independent of the differentiated variable.
This choice of sign avoids a second derivative of the reference density. -/
theorem JointScore.partner (h : JointScore μ u e) (hil : i ≠ l)
    (hb : PeriodicTest b) (hψ : PeriodicTest ψ) (j : Fin d) :
    (∫ z, b (z.2 i) * cellPartial j ψ (z.2 i - z.2 l) ∂μ) =
      ∫ z, component u e l j z * (b (z.2 i) * ψ (z.2 i - z.2 l)) ∂μ := by
  let f (x : Fin N → Cell d) := b (x i) * ψ (x i - x l)
  have hf : JointPeriodicTest f := by
    refine joint_of_periodic ((hb.1.comp (contDiff_apply ℝ (Cell d) i)).mul
      (hψ.1.comp ((contDiff_apply ℝ (Cell d) i).sub (contDiff_apply ℝ (Cell d) l)))) ?_
    intro a x
    have he : (x i + fun j => (a i j : ℝ)) - (x l + fun j => (a l j : ℝ)) =
        (x i - x l) + fun j => ((a i j - a l j : ℤ) : ℝ) := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
      ring
    simp only [f,Pi.add_apply,hb.2 (a i) (x i),he,hψ.2 (fun j => a i j - a l j) (x i - x l)]
  have hp (x : Fin N → Cell d) :
      jointPartial l j f x = -(b (x i) * cellPartial j ψ (x i - x l)) := by
    have hi := hasFDerivAt_apply (𝕜 := ℝ) i x
    have hl := hasFDerivAt_apply (𝕜 := ℝ) l x
    have hh := ((hb.1.differentiable (by simp) (x i)).hasFDerivAt.comp x hi).mul
      ((hψ.1.differentiable (by simp) (x i - x l)).hasFDerivAt.comp x (hi.sub hl))
    unfold jointPartial
    rw [show fderiv ℝ f x = _ from hh.fderiv]
    simp [hil, cellPartial, mul_comm]
  have hx : (∫ z, jointPartial l j f z.2 ∂μ) =
      -(∫ z, component u e l j z * f z.2 ∂μ) := h l j f hf
  simp only [hp, integral_neg, neg_inj] at hx
  exact hx

/-- Bounded periodic weights are approximated under a single observed
position. The other factor can include an unbounded score. -/
theorem ScoreObservation.weight_limit {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {X : Ω → Cell d} {v : Fin d → Ω → ℝ} (h : ScoreObservation ν X v)
    (hm : Measurable b) (hb : ∀ x, |b x| ≤ B)
    {a : Ω → ℝ} (ha : Integrable a ν) :
    Tendsto (fun n => ∫ z, a z * smoothSeq volume b n (X z) ∂ν) atTop
      (𝓝 (∫ z, a z * b (X z) ∂ν)) := by
  have hi : LocallyIntegrable b volume :=
    (locallyIntegrable_const B).mono hm.aestronglyMeasurable
      (ae_of_all _ fun x => (hb x).trans (Real.le_norm_self _))
  refine tendsto_integral_of_dominated_convergence (fun z => ‖a z‖ * B) (fun n =>
    ha.aestronglyMeasurable.mul (((smoothSeq_smooth hi n).continuous.measurable.comp
      h.measurable).aestronglyMeasurable)) (ha.norm.mul_const B)
      (fun n => ae_of_all _ fun z => ?_) ?_
  · dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (smoothSeq_bound hb n _) (norm_nonneg _)
  filter_upwards [h.ac (smoothSeq_ae hi)] with z hz
  exact hz.const_mul _

variable [IsProbabilityMeasure μ]

theorem FirstOrder.ScoredLaw.partner (h : ScoredLaw μ u e) (hil : i ≠ l)
    (hm : Measurable b) (hp : ∀ a : Fin d → ℤ, Function.Periodic b (fun k => (a k : ℝ)))
    (hb : ∀ x, |b x| ≤ B) (hψ : PeriodicTest ψ) (j : Fin d) :
    (∫ z, b (z.2 i) * cellPartial j ψ (z.2 i - z.2 l) ∂μ) =
      ∫ z, (component u e l j z * b (z.2 i)) * ψ (z.2 i - z.2 l) ∂μ := by
  have hd : Measurable (fun z : ℝ × (Fin N → Cell d) => z.2 i - z.2 l) := by fun_prop
  have h₁ := (h.position i).weight_limit hm hb
    (((hψ.partial j).memLp_comp μ hd).integrable le_top)
  have h₂ := (h.position i).weight_limit hm hb (((h.position l).integrable j).mul_of_top_left
    (hψ.memLp_comp μ hd))
  have h₃ (n : ℕ) := h.joint.partner hil (smoothSeq_potential hm hp hb n) hψ j
  simp only [Pi.mul_apply] at h₂
  have he := tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n => by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h₃ n)) h₂
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he
end JabinWang
