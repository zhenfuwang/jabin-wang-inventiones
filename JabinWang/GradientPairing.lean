import JabinWang.ExistenceControl

/-!
# Testing the trial gradients against small bounded coefficients
-/

namespace JabinWang

namespace Existence

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U : Ultrafilter ι} {q : ι → State μ J} {B C R : ℝ}

/-- Pointwise Young inequalities for the action and the entropy use
the same parameter. The exponential cost is paid against the absolute
value of the test coefficient. -/
theorem Trial.weighted_field_bound (v : Trial μ J) (j : J)
    (hh : (∫ x, v.H x ∂μ) ≤ B) (hi : (∫ x, v.I j x ∂μ) ≤ B)
    (hR : 0 ≤ R) (hC : 0 ≤ C) {b : Ω → ℝ} (hm : MemLp b ⊤ μ)
    (hb : ∀ᵐ x ∂μ, |b x| ≤ C) :
    |∫ x, v.w j x * b x ∂μ| * R ≤
      (B + B) * C + Real.exp (R ^ 2) * ∫ x, |b x| ∂μ := by
  have ht := ((v.current j).mul_of_top_left hm).abs.mul_const R
  have hp : Integrable (fun x => (v.I j x + v.H x) * C) μ :=
    ((v.action j).add v.entropy).mul_const C
  have ha := (hm.integrable le_top).abs.const_mul (Real.exp (R ^ 2))
  refine (mul_le_mul_of_nonneg_right (abs_integral_le_integral_abs) hR).trans ?_
  rw [← integral_mul_const]
  apply le_trans (b := ∫ x, (v.I j x + v.H x) * C + Real.exp (R ^ 2) * |b x| ∂μ)
  · refine integral_mono_ae ht (hp.add ha) ?_
    filter_upwards [hb] with x hx
    have h₁ : |v.w j x| * R ≤ v.I j x + v.H x + Real.exp (R ^ 2) := by
      have he : v.p x * R ^ 2 + (1 - Real.exp (R ^ 2)) ≤ v.H x :=
        entropy_support (v.nonneg x) _
      have hf : |v.w j x| * (2 * R) ≤ v.I j x + v.p x * R ^ 2 :=
        abs_bound (v.positive x) _ _
      linarith only [he, hf, mul_nonneg (abs_nonneg (v.w j x)) hR]
    rw [abs_mul,mul_right_comm]
    refine (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx
      (add_nonneg (v.I_nonneg j x) (v.H_nonneg x))) le_rfl
  rw [integral_add hp ha, integral_mul_const, integral_const_mul,
    integral_add (v.action j) v.entropy]
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add hi hh) hC) le_rfl

/-- Uniform control of pairings with coefficients tending to zero in
L¹. The trial budget can be passed to the weak limit for every fixed
coefficient, even one chosen after selecting the index. -/
def GradientPairing (U : Ultrafilter ι) (q : ι → State μ J) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∀ᶠ i in (U : Filter ι),
    ∀ {R C : ℝ}, 0 ≤ R → 0 ≤ C → ∀ {b : Ω → ℝ}, MemLp b ⊤ μ →
      (∀ᵐ x ∂μ, |b x| ≤ C) →
      |∫ x, (q i).w j x * b x ∂μ| * R ≤
        (B + B) * C + Real.exp (R ^ 2) * ∫ x, |b x| ∂μ

theorem Control.gradient_pairing {V : ι → Ultrafilter (Trial μ J)}
    (hb : Control (U.bind V) (fun v : Trial μ J => v) B)
    (hc : ∀ i, Converges μ (V i) Trial.toState (q i)) : GradientPairing U q := by
  refine ⟨B,hb.nonneg,fun j => ?_⟩
  have he : ∀ᶠ i in (U : Filter ι), ∀ᶠ v in (V i : Filter (Trial μ J)),
      (∫ x, v.H x ∂μ) ≤ B ∧ (∫ x, v.I j x ∂μ) ≤ B := hb.entropy.and (hb.action j)
  filter_upwards [he] with i hi
  intro R C hR hC b hm ha
  exact le_of_tendsto (((hc i).field j b hm).abs.mul_const R)
    (hi.mono fun v hv => v.weighted_field_bound j hv.1 hv.2 hR hC hm ha)

omit [IsFiniteMeasure μ] in
theorem GradientPairing.small (h : GradientPairing U q) (j : J) {b : ι → Ω → ℝ}
    (hC : 0 ≤ C) (hm : ∀ i, MemLp (b i) ⊤ μ) (hb : ∀ i, ∀ᵐ x ∂μ, |b i x| ≤ C)
    (hl : Tendsto (fun i => ∫ x, |b i x| ∂μ) U (𝓝 0)) :
    Tendsto (fun i => ∫ x, (q i).w j x * b i x ∂μ) U (𝓝 0) := by
  obtain ⟨B,hB,he⟩ := h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let R := ((B + B) * C + 1) / ε
  have hR : 0 < R := div_pos (by positivity) hε
  have ht := (hl.const_mul (Real.exp (R ^ 2))).eventually
    (gt_mem_nhds (show Real.exp (R ^ 2) * 0 < 1 by simp))
  filter_upwards [he j,ht] with i hi ht'
  rw [Real.dist_eq,sub_zero,← mul_lt_mul_iff_left₀ hR,
    show ε * R = (B + B) * C + 1 from mul_div_cancel₀ _ hε.ne']
  exact (hi hR.le hC (hm i) (hb i)).trans_lt (add_lt_add_left ht' _)

end Existence

end JabinWang
