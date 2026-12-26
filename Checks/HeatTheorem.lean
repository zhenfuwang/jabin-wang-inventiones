import Checks.HeatProfile
import Checks.SingularTheorem

/-!
# Nonstationary reference, line interaction and unbounded shear

The singular convolution is nonzero. It is tangent to the level sets
of the reference, so neither drift changes the heat equation. The
particle solution is uniform. Its entropy relative to the evolving
product law is strictly positive for every positive particle count.
-/

namespace JabinWang.Checks
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ} {σ σN t s : ℝ}

theorem heat_convolution (hσ : 0 < σ) (hs : 0 ≤ s) (x : Cell 2) :
    lineKernel 0 (fun y => heatProfile σ s (x - y)) = heatProfile σ s x - 1 := by
  have hr := heat_reference hσ s
  have he (a : ℝ) :
      heatProfile σ s (x - MeasurableEquiv.finTwoArrow.symm (a, 0)) = heatProfile σ s x := by
    simp [heatProfile, cosinePotential]
  simp only [lineKernel, if_true, integral_cell_sub (hr.periodic s) x,
    hr.mass s (right_mem_Icc.mpr hs), he]
  simp

theorem heat_convolution_pos (hσ : 0 < σ) (hs : 0 ≤ s) :
    0 < kernelConvolution lineKernel 0 (heatProfile σ s) 0 := by
  rw [lineKernel_mem.convolution_test ((heat_reference hσ s).slice s), heat_convolution hσ hs]
  exact sub_pos.mpr (heat_peak σ s)

theorem heat_line_equation (hσ : 0 < σ) (t : ℝ) :
    PointwiseReferenceEquation lineKernel (shearField singularProfile) 0
      (heatProfile σ) shearBasis σ t := by
  refine ae_of_all _ fun s => ae_of_all _ fun x => ?_
  have hd := lineKernel_solenoidal _ (((heat_reference hσ t).slice s).reflect x)
  rw [heat_equation, hd]
  simp [Fin.sum_univ_two, heat_horizontal, shearField, real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal, lineKernel]

theorem heat_strict_kl (hN : 0 < N) (hσ : 0 < σ) (hs : 0 ≤ s) :
    0 < particleKL (torusVolume 2) (fun _ : Fin N → Cell 2 => 1) (heatProfile σ s) := by
  have hr := heat_reference hσ s
  have hh := right_mem_Icc.mpr hs
  have hp : JointPeriodicTest (productDensity N (heatProfile σ s)) := by
    apply joint_of_periodic
    · exact contDiff_prod (f := fun i (x : Fin N → Cell 2) => heatProfile σ s (x i))
        fun i _ => (hr.slice s).1.comp (contDiff_apply ℝ (Cell 2) i)
    · intro b x
      exact Finset.prod_congr rfl fun i _ => hr.periodic s (b i) (x i)
  apply pos_iff_ne_zero.mpr
  intro hz
  have ha := (particleKL_eq_zero_iff (ae_of_all _ fun _ => zero_le_one) (by simp)
    (ae_of_all _ fun x => (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans (hr.lower s hh x))
    (hr.mass s hh)).mp hz
  have he := congrFun (joint_eq_const hp ha.symm) 0
  have hgt : 1 < (heatProfile σ s 0) ^ N := one_lt_pow₀ (heat_peak σ s) hN.ne'
  exact hgt.ne' (by simpa [productDensity] using he)

theorem heat_finite_kl (hN : 0 < N) (hσ : 0 < σ) (hs : 0 ≤ s) :
    particleKL (torusVolume 2) (fun _ : Fin N → Cell 2 => 1) (heatProfile σ s) ≠ ∞ := by
  have hr := heat_reference hσ s
  have hh := right_mem_Icc.mpr hs
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hp (x) := hc.trans_le (hr.lower s hh x)
  have hb (x) : ‖Real.log (heatProfile σ s x)‖ ≤
      max (-Real.log (1 / 2)) (Real.log (3 / 2)) := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨neg_le.mp ((le_max_left _ _).trans' (neg_le_neg (Real.log_le_log hc (hr.lower s hh x)))),
      (Real.log_le_log (hp x) (heat_bounds hσ hs x).2).trans (le_max_right _ _)⟩
  rw [particleKL_finite_iff hN (ae_of_all _ fun _ => zero_le_one) (by simp)
    hp (hr.mass s hh) (hr.slice s).1.continuous.measurable hb]
  simp [absoluteKL, densityKL]

theorem heat_line_theorem1 (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) :
    let F := shearField singularProfile
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := heatProfile σ
    let U := FirstOrder.extendedUpper p r lineKernel 0 t σ σN (1 / 2)
    ¬ MemLp F 2 (torusVolume 2) ∧ CompactFluxEquation lineKernel F r shearBasis σ t ∧
    ClosedEntropySolution p 0 shearBasis F 0 lineKernel σN t ∧
    ∀ s ∈ Icc 0 t, 0 < particleKL (torusVolume 2) (p s) (r s) ∧
      particleKL (torusVolume 2) (p s) (r s) ≤ U s ∧ U s < ∞ := by
  intro F p r U
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hu := lineKernel_theorem1 hN ht (hσ.trans_le hσN)
  have hw := hu.2.2.1.toCompactEntropySolution
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hF := (singularShear_current N).1
  have hr := heat_reference hσ t
  have heq := hr.compactFlux ht hk hd shearBasis_orthonormal hF (heat_line_equation hσ t)
  have hb := theorem1_compact hN ht hσ hσN (by norm_num : (0 : ℝ) < 1 / 2) e hk hd hF
    (hr.regularity ht.le) heq ⟨0, hw⟩
  have ha := hb.continuous ht hr.smooth.continuous.continuousOn (fun _ _ => continuousOn_const)
  refine ⟨hu.1, heq, hu.2.2.1, fun s hs => ⟨heat_strict_kl hN hσ hs.1, ha s hs, ?_⟩⟩
  have hi : particleKL (torusVolume 2) (p 0) (r 0) ≠ ∞ := heat_finite_kl hN hσ le_rfl
  dsimp only [U, FirstOrder.extendedUpper]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hi.lt_top, ENNReal.div_lt_top ENNReal.one_ne_top
      (by exact_mod_cast hN.ne')⟩, ENNReal.ofReal_lt_top⟩)

end JabinWang.Checks
