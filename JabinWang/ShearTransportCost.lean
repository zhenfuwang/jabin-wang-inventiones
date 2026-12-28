import JabinWang.ShearDirection
import JabinWang.ShearTraceInterval

/-!
# Transport by a shear and a singular mean field
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

open FlowEnergy Inviscid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {u : ℝ × Cell d → ℝ}
  {P : Fin d → Cell d → ℝ} {F : Cell d → E}

/-- An exponent-independent bound for transport by the convolution.
It vanishes with both negative norms. -/
noncomputable def cost (κ : KernelDistribution d) (B C : ℝ) : ℝ :=
  d * (negativeNorm κ * (d*C) * C) + B * (negativeNorm (kernelDiv κ) * (d*C))

theorem cost_nonneg (κ : KernelDistribution d) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ cost κ B C := by
  have hk := negativeNorm_nonneg κ
  have hd := negativeNorm_nonneg (kernelDiv κ)
  unfold cost
  positivity

theorem mean_lower (hv : Slice v P B C) (hC : 0 ≤ C) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hpq : p.HolderConjugate q) (hz : PeriodicTest z) (i : Fin d) :
    -(cost κ B C * moment q z) ≤ ∑ j, ∫ x, (v x * kernelConvolution κ j v x) *
      cellPartial j (fun y => sine i y * z y) x ∂torusVolume d := by
  let V := fun j => kernelConvolution κ j v
  let D := kernelConvolution (kernelDiv κ) () v
  have h : RelativeFlow.Divergence V D := kernel_divergence hv hC he hk hd
  have hB := (abs_nonneg _).trans (hv.upper 0)
  have ha (x) : |adv v P V D x| ≤ cost κ B C := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hb (j) : |V j x * P j x| ≤ negativeNorm κ * (d*C) * C := by
        rw [abs_mul]
        exact mul_le_mul (SingularFlow.slice_bound hv hk hC j x) (hv.bound j x)
          (abs_nonneg _) (mul_nonneg (negativeNorm_nonneg _) (by positivity))
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j)
    rw [abs_mul]
    exact mul_le_mul (hv.upper x) (SingularFlow.slice_bound hv hd hC () x) (abs_nonneg _) hB
  have hb := holder_bounded hpq (hv.adv_integrable h).aestronglyMeasurable
    (cost_nonneg κ hB hC) (ae_of_all _ ha) hz i
  have htest := (hv.adv_divergence h).test _ ((sine_test i).product hz)
  exact neg_le.mp (htest.symm.le.trans ((le_abs_self _).trans hb))

theorem split_transport (hv : Slice v P B C) (hC : 0 ≤ C) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hf : Profile i f) (hz : PeriodicTest z) :
    (∑ j, ∫ x, (v x * SingularFlow.velocity κ (shear i e f) e v j x) * cellPartial j z x
        ∂torusVolume d) = (∫ x, (v x * f x) * cellPartial i z x ∂torusVolume d) +
      (∑ j, ∫ x, (v x * kernelConvolution κ j v x) * cellPartial j z x ∂torusVolume d) := by
  have hi (g : Cell d → ℝ) (hg : Integrable g (torusVolume d)) (j) :
      Integrable (fun x => (v x * g x) * cellPartial j z x) (torusVolume d) :=
    (hz.partial j).integrable_mul_right
      (hg.bdd_mul hv.continuous.aestronglyMeasurable ⟨B,hv.upper⟩)
  have heq (j) : (∫ x, (v x * SingularFlow.velocity κ (shear i e f) e v j x) *
        cellPartial j z x ∂torusVolume d) =
      (if i = j then ∫ x, (v x * f x) * cellPartial i z x ∂torusVolume d else 0) +
        ∫ x, (v x * kernelConvolution κ j v x) * cellPartial j z x ∂torusVolume d := by
    by_cases h : i = j
    · subst j
      simp only [SingularFlow.velocity,shear_component he,ite_true,mul_add,add_mul]
      exact integral_add (hi _ hf.integrable i) (hi _ (SingularFlow.slice_integrable hv hk hC i) i)
    simp [SingularFlow.velocity,shear_component he,h]
  simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end ShearRegularity

end JabinWang
