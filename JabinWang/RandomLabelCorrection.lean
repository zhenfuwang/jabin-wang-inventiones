import JabinWang.RandomLabelTail

/-!
# Exact expected correction in the logarithmic tangent majorant
-/

namespace JabinWang
namespace RandomLabel

open MeasureTheory Finset Real Filter
open scoped Topology ENNReal

noncomputable section

variable {X : Type*} {N : ℕ} {u : X → ℝ}

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

local notation "ν" => Measure.pi (fun _ : Fin N => μ)

def majorant (u : X → ℝ) (i : Fin N) (x : Fin N → X) :=
  remainder N (u (x i)) + N * (randomLabel N u x * weight N (u (x i))) -
    u (x i) * weight N (u (x i)) - N * weight N (u (x i))

theorem majorant_integral (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (hf : FiniteEntropyDensity μ u) (i : Fin N) :
    Integrable (majorant u i) ν ∧ (∫ x, majorant u i x ∂ν) =
      (∫ y, remainder N (u y) ∂μ) - ∫ y, weight N (u y) ∂μ := by
  have hN := Fin.pos i
  let w := weight N ∘ u
  have hw : Measurable w := measurable_weight N hu
  have hb : MemLp w ∞ μ := weight_top hN hu hp
  have hi := hb.integrable (by simp)
  have hj : Integrable (fun y => u y * w y) μ := hf.integrable.mul_of_top_left hb
  have hh := randomLabel_pairing hu hf.integrable hw hi hj i
  have hr := remainder_integrable N hu hp hf
  have he := measurePreserving_eval (fun _ : Fin N => μ) i
  have h₁ := he.integrable_comp_of_integrable hr
  have h₂ := hh.1.const_mul (N:ℝ)
  have h₃ := he.integrable_comp_of_integrable hj
  have h₄ := (he.integrable_comp_of_integrable hi).const_mul (N:ℝ)
  refine ⟨((h₁.add h₂).sub h₃).sub h₄,?_⟩
  change (∫ x, (remainder N ∘ u) (x i) + N * (randomLabel N u x * w (x i)) -
      u (x i) * w (x i) - N * w (x i) ∂ν) = _
  erw [integral_sub ((h₁.add h₂).sub h₃) h₄,integral_sub (h₁.add h₂) h₃,
    integral_add h₁ h₂,integral_const_mul,integral_const_mul,hh.2,hf.mass]
  have hm := integral_preserving he (measurable_remainder N hu)
  have hn := integral_preserving he (hu.mul hw)
  have ho := integral_preserving he hw
  simp only [Function.comp_def,Function.eval] at hm hn ho ⊢
  rw [hm,hn,ho,mul_div_cancel₀ _ (Nat.cast_pos.mpr hN).ne']
  simp only [w,Function.comp_apply]
  ring

omit [MeasurableSpace X] in
theorem entropy_majorant (hN : 0 < N) (hp : ∀ x, 0 ≤ u x) (x : Fin N → X) :
    randomLabel N u x * log (randomLabel N u x) ≤
      (∑ i, majorant u i x) / N := by
  have he : randomLabel N u x * log (randomLabel N u x) =
      (∑ i, u (x i) * log (randomLabel N u x)) / N := by
    rw [← Finset.sum_mul,← div_mul_eq_mul_div]
    rfl
  rw [he]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    tangent hN (hp _) (le_randomLabel hp x i)) (Nat.cast_nonneg _)

end

end RandomLabel

end JabinWang
