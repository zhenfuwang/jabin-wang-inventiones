import JabinWang.CyclicMarginal
import JabinWang.ParticleKL
import JabinWang.PairTestLaw
import JabinWang.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# A single biased particle at a uniformly chosen label
-/

namespace JabinWang
open MeasureTheory Finset Real
open scoped ENNReal

variable {X : Type*} {N : ℕ} {u : X → ℝ}

/-- Sample one label uniformly, draw that particle from the density `u`,
and sample the remaining labels independently from the reference law. -/
noncomputable def randomLabel (N : ℕ) (u : X → ℝ) (x : Fin N → X) : ℝ :=
  (∑ i, u (x i)) / N

theorem randomLabel_nonneg (hu : ∀ x, 0 ≤ u x) (x : Fin N → X) :
    0 ≤ randomLabel N u x :=
  div_nonneg (sum_nonneg fun i _ => hu (x i)) (Nat.cast_nonneg _)

theorem le_randomLabel (hu : ∀ x, 0 ≤ u x) (x : Fin N → X) (i : Fin N) :
    u (x i) ≤ N * randomLabel N u x := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)).ne'
  rw [randomLabel,mul_div_cancel₀ _ hn]
  exact single_le_sum (f := fun i => u (x i)) (fun j _ => hu (x j)) (mem_univ i)

variable [MeasurableSpace X] {μ : Measure X}

theorem randomLabel_measurable (N : ℕ) (hu : Measurable u) : Measurable (randomLabel N u) :=
  (Finset.measurable_sum _ fun i _ => hu.comp (measurable_pi_apply i)).div_const _

theorem randomLabel_exchangeable (μ : Measure X) (N : ℕ) (u : X → ℝ) :
    ExchangeableDensity μ (randomLabel N u) := by
  intro e
  exact ae_of_all _ fun x => congrArg (· / (N : ℝ)) (Equiv.sum_comp e (fun i => u (x i)))

variable [IsProbabilityMeasure μ]

local notation "ν" => Measure.pi (fun _ : Fin N => μ)

theorem randomLabel_integrable (N : ℕ) (hi : Integrable u μ) :
    Integrable (randomLabel N u) (Measure.pi fun _ => μ) :=
  (integrable_finset_sum _ (fun i _ =>
    (measurePreserving_eval (fun _ : Fin N => μ) i).integrable_comp_of_integrable hi)).div_const _

theorem randomLabel_integral (hN : 0 < N) (hu : Measurable u) (hi : Integrable u μ) :
    (∫ x, randomLabel N u x ∂ν) = ∫ y, u y ∂μ := by
  unfold randomLabel
  rw [integral_div,integral_finset_sum]
  · have he (i : Fin N) : (∫ x, u (x i) ∂ν) = ∫ y, u y ∂μ :=
      integral_preserving (measurePreserving_eval (fun _ : Fin N => μ) i) hu
    simp [he,hN.ne']
  · exact fun i _ => (measurePreserving_eval (fun _ : Fin N => μ) i).integrable_comp_of_integrable hi

/-- Averaging over the location of the bias cannot increase the joint entropy. -/
theorem randomLabel_entropy (hN : 0 < N) (hu : Measurable u)
    (hp : ∀ x, 0 ≤ u x) (hf : FiniteEntropyDensity μ u) :
    FiniteEntropyDensity ν (randomLabel N u) ∧ absoluteKL ν (randomLabel N u) ≤ absoluteKL μ u := by
  let f := randomLabel N u
  let g := fun y => u y * log (u y)
  have hn : ∀ᵐ x ∂ν, 0 ≤ f x := ae_of_all _ (randomLabel_nonneg hp)
  have hm : (∫ x, f x ∂ν) = 1 := (randomLabel_integral hN hu hf.integrable).trans hf.mass
  have hi : Integrable (randomLabel N g) ν := randomLabel_integrable N hf.finite
  have hw : ∑ _ : Fin N, (N : ℝ)⁻¹ = 1 := by simp [hN.ne']
  have hb (x : Fin N → X) : f x * log (f x) ≤ randomLabel N g x := by
    have h := convexOn_mul_log.map_sum_le (p := fun i => u (x i))
      (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg N)) hw (fun i _ => hp (x i))
    simpa only [f,g,randomLabel,smul_eq_mul,← mul_sum,div_eq_inv_mul] using h
  have hv : Integrable (fun x => f x * log (f x)) ν := by
    have hmf : Measurable f := randomLabel_measurable N hu
    refine (hi.norm.add (integrable_const (1 : ℝ))).mono' (hmf.mul hmf.log).aestronglyMeasurable ?_
    filter_upwards [hn] with x hx
    have ht := mul_le_entropy_exp hx 0 zero_lt_one
    simp only [log_one,exp_zero,div_one] at ht
    simp only [Pi.add_apply,norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (randomLabel N g x)],
      by linarith [hb x,le_abs_self (randomLabel N g x)]⟩
  refine ⟨⟨hn,hm,hv⟩,?_⟩
  obtain ⟨ha,he⟩ := absoluteKL_formula hn hm
  obtain ⟨ha',he'⟩ := absoluteKL_formula hf.nonneg hf.mass
  rw [← ENNReal.toReal_le_toReal (ha.mpr hv) (ha'.mpr hf.finite),he,he']
  exact (integral_mono hv hi hb).trans_eq (randomLabel_integral hN (hu.mul hu.log) hf.finite)

theorem randomLabel_particleKL (hN : 0 < N) (hu : Measurable u)
    (hp : ∀ x, 0 ≤ u x) (hf : FiniteEntropyDensity μ u) :
    particleKL μ (randomLabel N u) (fun _ => 1) ≤ absoluteKL μ u / N := by
  have he : productDensity N (fun _ : X => (1 : ℝ)) = fun _ => 1 := by
    funext x
    simp [productDensity]
  rw [particleKL,he]
  exact ENNReal.div_le_div_right (randomLabel_entropy hN hu hp hf).2 _

end JabinWang
