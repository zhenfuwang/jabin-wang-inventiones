import Checks.Compact
import Checks.Drift.SingularProfile
import JabinWang.Theorem1Closed

/-!
# Changing the terminal law to a different probability density

The distributional formulation and the almost everywhere inequality
are unchanged. Even nonnegative normalized data at every time cannot
force the bound on a freely assigned terminal slice. The selected trace
satisfies both estimates.
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter
open scoped ENNReal

/-- A probability law of entropy 2 relative to normalized volume. -/
noncomputable def strip (x : Cell 2) : ℝ :=
  (Ico 0 (Real.exp (-2))).indicator (fun _ => Real.exp 2) (x 1)

theorem strip_measurable : Measurable strip :=
  (measurable_const.indicator measurableSet_Ico).comp shear_projection.measurable

theorem strip_nonneg (x : Cell 2) : 0 ≤ strip x :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem strip_mass : (∫ x, strip x ∂torusVolume 2) = 1 := by
  let S := Ico 0 (Real.exp (-2))
  have hS : S ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_right (Real.exp_le_one_iff.mpr (by norm_num))
  have hs : MeasurableSet S := measurableSet_Ico
  have hi : Measurable (S.indicator (fun _ => Real.exp 2)) := measurable_const.indicator hs
  change (∫ x : Cell 2, S.indicator (fun _ => Real.exp 2) (x 1) ∂torusVolume 2) = 1
  rw [← integral_map shear_projection.measurable.aemeasurable hi.aestronglyMeasurable,
    shear_projection.map_eq, integral_indicator hs, Measure.restrict_restrict hs,
    inter_eq_left.mpr hS, integral_const, smul_eq_mul, measureReal_def,
    Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem strip_entropy {N : ℕ} (hN : 0 < N) :
    particleKL (torusVolume 2) (productDensity N strip) (fun _ => 1) = 2 := by
  let m := Measure.pi (fun _ : Fin N => torusVolume 2)
  let p := productDensity N strip
  have hp : ∀ x, 0 ≤ p x := fun _ => Finset.prod_nonneg fun _ _ => strip_nonneg _
  have hm := integral_productDensity N strip_mass
  have he : (fun x => p x * Real.log (p x)) = fun x => p x * (N * (2 : ℝ)) := by
    funext x
    by_cases hz : p x = 0
    · simp [hz]
    have ha (i : Fin N) : strip (x i) = Real.exp 2 := by
      by_contra hn
      have hzero : strip (x i) = 0 := by
        unfold strip at *
        exact indicator_of_notMem (fun h => hn (indicator_of_mem h _)) _
      exact hz (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
    have hpos (i : Fin N) : 0 < strip (x i) := (Real.exp_pos _).trans_eq (ha i).symm
    rw [show Real.log (p x) = _ from log_productDensity hpos]
    simp [ha]
  have hk := particleKL_formula (ν := torusVolume 2) hN (ae_of_all _ hp) hm
    (a := fun _ => 1) (ae_of_all _ fun _ => one_pos) (by simp)
  have hfin : particleKL (torusVolume 2) p (fun _ => 1) ≠ ∞ := by
    apply hk.1.mpr
    simpa only [productDensity, Finset.prod_const_one, div_one, p, he] using
      ((integrable_of_integral_eq_one hm).mul_const ((N : ℝ) * 2)).congr
        (ae_of_all m fun x => (congrFun he x).symm)
  have hv := hk.2
  have hprod : productDensity N (fun _ : Cell 2 => 1) = fun _ => 1 := by
    funext x
    simp [productDensity]
  rw [particleEntropy, normalizedRelativeEntropy, hprod] at hv
  simp only [div_one] at hv
  change _ = (∫ x, p x * Real.log (p x) ∂m) / N at hv
  rw [he, integral_mul_const, show (∫ x, p x ∂m) = 1 from hm, one_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')] at hv
  exact (ENNReal.toReal_eq_toReal_iff' hfin (by norm_num)).mp (by simpa using hv)

/-- This density is symmetric, nonnegative and normalized at every time.
It satisfies Definition 2, but its terminal value has relative entropy
2 per particle. Selecting the trace restores both inequalities. -/
theorem terminal_probability {N : ℕ} {t σ : ℝ} (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) :
    let p := fun (s : ℝ) (x : Fin N → Cell 2) => if s = t then productDensity N strip x else 1
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let F := shearField singularProfile
    (∀ s x, 0 ≤ p s x) ∧ (∀ s, (∫ x, p s x ∂Measure.pi fun _ => torusVolume 2) = 1) ∧
    EntropySolution p shearBasis F 0 0 σ t ∧
    FirstOrder.extendedUpper p r 0 0 t σ σ 1 t < particleKL (torusVolume 2) (p t) (r t) ∧
    ∃ q w, ParticleVersion p q t ∧ ClosedEntropySolution q w shearBasis F 0 0 σ t ∧
      (q t =ᵐ[Measure.pi (fun _ => torusVolume 2)] fun _ => 1) ∧
      ExtendedDissipation q w 0 0 σ t ∧ particleKL (torusVolume 2) (q t) (r t) ≤ 1 / N := by
  intro p r F
  let a := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
  have hv : ParticleVersion a p t := by
    refine ⟨measurable_const, Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      ((measurable_productDensity N strip_measurable).comp measurable_snd) measurable_const,
      by simp [p, a, ht.ne], ?_⟩
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hne] with s hs
    simp [a, p, hs]
  obtain ⟨heq, ha, _, _⟩ := compact_shear hN ht hσ
  have hp := ha.congr hv
  have hu (s) : FirstOrder.extendedUpper p r 0 0 t σ σ 1 s = 1 / N := by
    simp [FirstOrder.extendedUpper, (zero_kernel_split (d := 2)).1, particleKL, densityKL,
      productDensity, p, r, ht.ne]
  have hk : NegSobolev (0 : KernelDistribution 2) := ⟨0, zero_size (Fin 2)⟩
  have hd : NegSobolev (kernelDiv (0 : KernelDistribution 2)) := by
    have he : kernelDiv (0 : KernelDistribution 2) = 0 := by
      funext i φ
      simp [kernelDiv]
    rw [he]
    exact ⟨0, zero_size Unit⟩
  obtain ⟨w, _, v, q, hr, _, _, hq, hc, _, hb, htr⟩ :=
    theorem1_closed hN ht hσ le_rfl zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
      hk hd (singularShear_current N).1 (uniform_reference 2 t) heq hp
  have hs := right_mem_Icc.mpr ht.le
  have h0 : particleKL (torusVolume 2) (p 0) (r 0) ≠ ∞ := by
    simp [particleKL, densityKL, productDensity, p, r, ht.ne]
  refine ⟨?_, ?_, hp, ?_, q, w, hq, hc, ?_, hc.inequality t hs, ?_⟩
  · intro s x
    by_cases he : s = t
    · simpa only [p, if_pos he, productDensity] using
        (Finset.prod_nonneg (s := Finset.univ) (f := fun i => strip (x i)) fun _ _ => strip_nonneg _)
    · simp [p, he]
  · intro s
    by_cases he : s = t
    · simpa only [p, if_pos he] using integral_productDensity N strip_mass
    · simp [p, he]
  · rw [hu, show p t = productDensity N strip from by ext; simp [p], strip_entropy hN]
    have hn : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast hN
    rw [one_div]
    exact (ENNReal.inv_le_one.mpr hn).trans_lt (by norm_num)
  · refine (htr h0).eq_of_jointConvergence hs ?_
    intro φ _
    exact tendsto_const_nhds.congr' (hv.pairing t φ)
  · have hm := hb t hs
    rw [hu, hr.eq_of_continuous ht continuousOn_const hr.agree hs] at hm
    exact hm

end JabinWang.Checks
