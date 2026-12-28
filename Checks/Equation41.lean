import Checks.Lemma3
import Checks.HeatTheorem
import JabinWang.SmoothCurvatureRate
import JabinWang.Equation41
import JabinWang.Lemma2Solenoidal

/-!
# The signed split with a line current and nonzero pressure
-/

namespace JabinWang
open MeasureTheory Filter Set Real FirstOrder
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.Compression
noncomputable section


open Jump Waves

theorem decomposition :
    ∃ W, KernelSplit force W smooth (max (negativeNorm lineKernel) 1) := by
  obtain ⟨W,h⟩ := lineKernel_solenoidal.split lineKernel_mem.attained
  refine ⟨W,h.matrix_meas,h.matrix_per,
    fun i j x => (h.matrix_bound i j x).trans (le_max_left _ _),h.matrix_zero,
    fun i => (smooth_test i).1.continuous.measurable,fun i => (smooth_test i).2,
    fun i x => (smooth_bound i x).trans (le_max_right _ _),?_,smooth_mean,?_,?_⟩
  · intro i
    by_cases he : i = 1 <;> simp [smooth,he,sine]
  · intro i φ hφ
    simp only [force,Pi.add_apply,functionKernel,h.action i φ hφ,Pi.zero_apply,
      zero_mul,integral_zero]
    ring
  · intro φ hφ
    rw [force,lineKernel_solenoidal.div_add _ hφ]
    rfl

theorem line_signed : signedInteraction μ lineKernel (fun _ => 1) 0 = 0 := by
  have hz (i j : Fin 2) : particleAction μ lineKernel j i (fun _ => 0) = 0 := by
    unfold particleAction
    simp only [pairRow,zero_mul,integral_zero,Finset.sum_const_zero,zero_div]
    exact Tendsto.limUnder_eq tendsto_const_nhds
  rw [signedInteraction,lineKernel_solenoidal.divergenceDifference_eq_zero uniform μ]
  simp [velocityDifference,RelativeFlow.score,hz]

/-- The bounded part accounts for the full pressure, even though the
original kernel cannot be represented by an integrable function. -/
theorem smooth_signed : signedInteraction μ (functionKernel smooth) (fun _ => 1) 0 = 1/4 := by
  obtain ⟨W,h⟩ := decomposition
  have hg : GradientSize (0 : Fin 2 → Cell 2 → ℝ) 0 := ⟨le_rfl,by simp⟩
  have hsum := h.signed_split_sobolev (le_max_of_le_right zero_le_one)
    probability uniform one_pos (by simp) (by simp) hg
  have he : force - functionKernel smooth = lineKernel := add_sub_cancel_left _ _
  rw [← μ,he,line_signed,zero_add] at hsum
  exact hsum.symm.trans signed


/-- Both viscosities are arbitrary and positive. In particular the
particle viscosity need not dominate the reference viscosity. -/
theorem heat_balance {N : ℕ} {T σ τ : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hτ : 0 < τ) :
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    ∃ q w v, Equation41 p q w shearBasis (heatProfile σ) v
      (shearField singularProfile) 0 lineKernel σ τ T (1 / 2) := by
  intro p
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hF := (singularShear_current N).1
  have hr := heat_reference hσ T
  have hsol := uniform_solenoidal_closed N hT hτ e hk lineKernel_solenoidal hF
  have heq := hr.compactFlux hT hk hd shearBasis_orthonormal hF (heat_line_equation hσ T)
  exact equation41 hN hT hτ e hk hd hF (by simp [p,absoluteKL,densityKL])
    ⟨0,hsol.toCompactEntropySolution⟩ (by norm_num : (0:ℝ) < 1/2)
    ((hr.regularity hT.le).data (referenceExponent_mem _)).1 heq hr.curvature_finite

end
end Checks.Compression
end JabinWang
