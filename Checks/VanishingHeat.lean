import Checks.HeatTensors
import Checks.GibbsTheorem

/-!
# Heat flow at particle diffusivity 1/N and zero limiting viscosity

The limiting density is stationary. All normalized initial entropies
coincide. At times at least N the Fourier observation still gives a
fixed positive lower bound for relative entropy per particle.
-/

namespace JabinWang.Checks.VanishingHeat
open MeasureTheory Real Set
open scoped ENNReal

variable {N : ℕ} {s t : ℝ}

theorem stationary (s : ℝ) : heatProfile 0 s = heatProfile 1 0 := by
  funext x
  simp [heatProfile, heatAmplitude]

theorem reference (t : ℝ) : SmoothReference (heatProfile 0) t (1 / 2) := by
  have hr := heat_reference zero_lt_one 0
  refine ⟨?_, fun s => ?_, fun s _ x => ?_, fun s _ => ?_⟩
  · have he : Function.uncurry (heatProfile 0) = heatProfile 1 0 ∘ Prod.snd := by
      funext p
      exact congrFun (stationary p.1) p.2
    rw [he]
    exact (hr.slice 0).1.comp contDiff_snd
  · rw [stationary]
    exact hr.periodic 0
  · rw [stationary]
    exact hr.lower 0 (by simp) x
  · rw [stationary]
    exact hr.mass 0 (by simp)

theorem equation (σ t : ℝ) :
    PointwiseReferenceEquation 0 0 0 (heatProfile σ) shearBasis σ t := by
  refine ae_of_all _ fun s => ae_of_all _ fun x => ?_
  rw [heat_equation]
  simp [kernelDiv]

theorem solution (hN : 0 < N) (ht : 0 < t) :
    EntropySolution (heatParticles N (1 / N) t) shearBasis 0 0 0 (1 / N) t := by
  have hp : 0 < 1 / (N : ℝ) := by positivity
  exact tensor_solution ht (by norm_num : (0 : ℝ) < 1 / 2) hp (EuclideanSpace.basisFun (Fin 2) ℝ)
    (zero_field _) (heat_reference hp t) (equation _ t) N

theorem initial (hN : 0 < N) (ht : 0 ≤ t) :
    absoluteKL (Measure.pi fun _ => torusVolume 2) (heatParticles N (1 / N) t 0) / N =
      absoluteKL (torusVolume 2) (heatProfile 1 0) := by
  have hr := heat_reference zero_lt_one 0
  have he : heatProfile (1 / N) 0 = heatProfile 1 0 := by
    funext x
    simp [heatProfile, heatAmplitude]
  rw [heatParticles_at _ _ (left_mem_Icc.mpr ht), he]
  have hu : productDensity N (fun _ : Cell 2 => 1) = fun _ => 1 := by
    funext x
    simp [productDensity]
  simpa only [particleKL, hu, absoluteKL] using particleKL_tensor hN
    (μ := torusVolume 2) (p := heatProfile 1 0) (r := fun _ => 1)
    (ae_of_all _ fun x => le_trans (by norm_num) (hr.lower 0 (by simp) x))
    (ae_of_all _ fun _ => zero_lt_one) (hr.mass 0 (by simp)) (by simp)

noncomputable def gap : ℝ := ((heatAmplitude 1 0 / 2 - heatAmplitude 1 1 / 2)^2 / 2)

theorem decay : heatAmplitude 1 1 < heatAmplitude 1 0 := by
  unfold heatAmplitude
  simp only [mul_one, mul_zero]
  exact div_lt_div_of_pos_right (exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))) (by norm_num)

theorem gap_pos : 0 < gap := by
  have ha := sub_pos.mpr (div_lt_div_of_pos_right decay (by norm_num : (0 : ℝ) < 2))
  unfold gap
  positivity

theorem lower (hN : 0 < N) (hs : s ∈ Icc (N : ℝ) t) :
    ENNReal.ofReal gap ≤ particleKL (torusVolume 2) (heatParticles N (1 / N) t s)
      (heatProfile 0 s) := by
  have hs' := Icc_subset_Icc_left (Nat.cast_nonneg N) hs
  have hp := heat_reference (show 0 < 1 / (N : ℝ) by positivity) t
  have hr := reference t
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have h := particleKL_tensor_observation hN
    (ae_of_all _ fun x => hhalf.le.trans (hp.lower s hs' x)) (hp.mass s hs')
    (fun x => hhalf.trans_le (hr.lower s hs' x)) (hr.slice s).1.continuous.measurable
    (hr.mass s hs') (cosine_pair (1 : Fin 2)).test.1.continuous.measurable
    (fun x => abs_cos_le_one _)
  rw [stationary s, heat_expectation, heat_expectation] at h
  rw [heatParticles_at _ _ hs', stationary s]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  have he : heatAmplitude (1 / N) s ≤ heatAmplitude 1 1 := by
    unfold heatAmplitude
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [exp_le_exp, mul_assoc, mul_one, mul_one]
    have htime : 1 ≤ 1 / (N : ℝ) * s := by
      rw [one_div, le_inv_mul_iff₀ (by positivity : 0 < (N : ℝ))]
      simpa using hs.1
    simpa only [mul_one] using mul_le_mul_of_nonpos_left htime
      (neg_nonpos.mpr (sq_nonneg (2 * π)))
  unfold gap
  rw [← neg_sq (heatAmplitude (1 / N) s / 2 - _), neg_sub]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith [decay])
    (by linarith) 2) (by norm_num)

end JabinWang.Checks.VanishingHeat
