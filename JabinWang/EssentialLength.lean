import JabinWang.Lemma3Sobolev
import JabinWang.DivergenceSize
import JabinWang.Theorem4
import JabinWang.SkewPotential

/-!
# Essential Euclidean norms for the interaction estimates
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

/-- Euclidean length in the coordinate convention of the paper. -/
noncomputable def vectorLength (g : Fin d → Cell d → ℝ) (x : Cell d) : ℝ :=
  Real.sqrt (∑ j, g j x ^ 2)

noncomputable def vectorSup (g : Fin d → Cell d → ℝ) : ℝ :=
  (eLpNorm (vectorLength g) ∞ (torusVolume d)).toReal

theorem vectorLength_sq (g : Fin d → Cell d → ℝ) (x : Cell d) :
    vectorLength g x ^ 2 = ∑ j, g j x ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem scalar_essential_bound (hf : MemLp f ∞ (torusVolume d)) :
    ∀ᵐ x ∂torusVolume d, |f x| ≤ divergenceSize f :=
  cell_linf_bound hf

theorem gradientSize_of_mem (hg : MemLp (vectorLength g) ∞ (torusVolume d)) :
    GradientSize g (vectorSup g) := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  filter_upwards [scalar_essential_bound hg] with x hx
  rw [← vectorLength_sq]
  exact sq_le_sq.mpr (hx.trans (le_abs_self _))

theorem GradientSize.entry (hg : GradientSize g G) (j : Fin d) :
    ∀ᵐ x ∂torusVolume d, |g j x| ≤ G := by
  filter_upwards [hg.bound] with x hx
  refine le_of_sq_le_sq ?_ hg.nonneg
  rw [sq_abs]
  exact (single_le_sum (f := fun k => g k x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans hx

theorem SpatialSobolev.vector_mem (h : SpatialSobolev r D M) :
    MemLp (vectorLength D.grad) ∞ (torusVolume d) := by
  have hg := GradientSize.of_components (sobolevGradientBound_nonneg d M)
    (g := D.grad) (fun j => ae_restrict_of_ae (h.gradient j))
  have hm : Measurable (vectorLength D.grad) := by
    unfold vectorLength
    exact (Finset.measurable_sum _ fun k _ => (h.grad k).measurable.pow_const _).sqrt
  refine memLp_top_of_bound hm.aestronglyMeasurable (Real.sqrt d * sobolevGradientBound d M) ?_
  filter_upwards [hg.bound] with x hx
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq (by rw [sq_abs,vectorLength_sq]; exact hx) hg.nonneg

theorem SpatialSobolev.hessian_growth (h : SpatialSobolev r D M)
    (ha : lpRate (torusVolume d) (hessianLength D.hess) < ⊤) :
    LpGrowth (torusVolume d) (hessianLength D.hess)
      (lpRate (torusVolume d) (hessianLength D.hess)).toReal := by
  refine lpGrowth_of_rate (Measurable.aestronglyMeasurable ?_) ha
  unfold hessianLength
  exact (Finset.measurable_sum _ fun k _ => (h.hess k).measurable.pow_const _).sqrt

theorem BoundedKernelDensity.of_mem (hd : ∀ j, KernelDensity κ j (L j))
    (hl : MemLp (vectorLength L) ∞ (torusVolume d)) :
    BoundedKernelDensity κ L (vectorSup L) :=
  ⟨ENNReal.toReal_nonneg,hd,(gradientSize_of_mem hl).bound⟩
end JabinWang
