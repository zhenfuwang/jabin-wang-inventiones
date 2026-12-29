import JabinWang.WeakMollification
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the velocity cutoff

The derivative and the function need only be integrable. In particular
there is no pointwise boundary condition at infinity.
-/

namespace JabinWang

open MeasureTheory Filter
open scoped ContDiff Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G]
  {ν : Measure G} {f g : G → ℝ} {v : G}

/-- An integrable distributional derivative of an integrable function
has zero integral on the whole velocity space. -/
theorem WeakPartial.integral_zero (hw : WeakPartial ν f g v) (hf : Integrable f ν)
    (hg : Integrable g ν) : ∫ x, g x ∂ν = 0 := by
  let φ : ContDiffBump (0:G) := ⟨1, 2, by norm_num, by norm_num⟩
  let c (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
  let ψ (n : ℕ) (x : G) := φ (c n • x)
  have hφ : ContDiff ℝ ∞ (φ : G → ℝ) := φ.contDiff
  have hc (n : ℕ) : 0 < c n := by unfold c; positivity
  have hψ (n) : ContDiff ℝ ∞ (ψ n) := hφ.comp (contDiff_const.smul contDiff_id)
  have he (n) := hw (ψ n) (hψ n) (φ.hasCompactSupport.comp_smul (hc n).ne')
  have hφ' := hφ.continuous_fderiv (by simp)
  obtain ⟨B,hB⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hφ'
  have hd (n : ℕ) (x : G) :
      fderiv ℝ (ψ n) x v = c n * fderiv ℝ (φ : G → ℝ) (c n • x) v := by
    have h := ((hφ.differentiable (by simp) (c n • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (c n))).fderiv
    change fderiv ℝ (ψ n) x = _ at h
    rw [h]
    simp
  have hc0 : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx (x : G) : Tendsto (fun n => c n • x) atTop (𝓝 0) := by
    simpa using hc0.smul_const x
  have hlim : Tendsto (fun n => ∫ x, f x * fderiv ℝ (ψ n) x v ∂ν) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∫ _ : G, (0:ℝ) ∂ν from (MeasureTheory.integral_zero _ _).symm]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * (B * ‖v‖))
      (fun n => hf.aestronglyMeasurable.mul
        (((hψ n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
      (hf.norm.mul_const _) (fun n => ae_of_all ν fun x => ?_) (ae_of_all ν fun x => ?_)
    · rw [hd, norm_mul, norm_mul, Real.norm_of_nonneg (hc n).le]
      have hc1 : c n ≤ 1 := by
        unfold c
        rw [div_le_one (by positivity)]
        simp
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hc1).trans
        (((fderiv ℝ (φ : G → ℝ) (c n • x)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)))) (norm_nonneg _)
    · simp_rw [hd]
      have hu := (hφ'.clm_apply (continuous_const (y := v))).continuousAt.tendsto.comp (hx x)
      simpa only [Function.comp_def,zero_mul,mul_zero] using (hc0.mul hu).const_mul (f x)
  have hlim' : Tendsto (fun n => ∫ x, g x * ψ n x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
      (fun n => hg.aestronglyMeasurable.mul (hψ n).continuous.aestronglyMeasurable)
      hg.norm (fun n => ae_of_all ν fun x => ?_) (ae_of_all ν fun x => ?_)
    · rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ ψ n x from φ.nonneg)]
      exact mul_le_of_le_one_right (norm_nonneg _) φ.le_one
    · have hu : Tendsto (fun n => ψ n x) atTop (𝓝 1) := by
        simpa only [φ.eventuallyEq_one.eq_of_nhds,Pi.one_apply] using
          hφ.continuous.continuousAt.tendsto.comp (hx x)
      simpa using hu.const_mul (g x)
  simp_rw [he] at hlim
  exact neg_eq_zero.mp (tendsto_nhds_unique hlim'.neg hlim)

end JabinWang
