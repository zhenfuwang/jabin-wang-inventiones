import JabinWang.JFA.Drifts
import JabinWang.EntropyDual

/-!
# Variational entropy with possible vacuum in both densities

A test supported on the zero set of the reference first forces absolute
continuity. We can then apply entropy duality to the likelihood ratio
relative to the reference probability, with reference density one.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {p q φ : Y → ℝ} {B : ℝ}

/-- Test the zero set before changing the base measure. -/
theorem dominated_of_tests (hp : Density m p) (hq : Density m q)
    (h : ∀ φ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) → entropyTest m p q φ ≤ B) :
    DominatedDensities m p q := by
  let A := {x | q x = 0}
  have hm : MeasurableSet A := measurableSet_eq_fun hq.measurable measurable_const
  let f := A.indicator p
  have hi : Integrable f m := hp.integrable.indicator hm
  have hn : ∀ x, 0 ≤ f x := indicator_nonneg fun x _ => hp.nonneg x
  have hb (c : ℝ) : c * (∫ x, f x ∂m) ≤ B := by
    let φ := A.indicator (fun _ => c)
    have hf : Measurable φ := measurable_const.indicator hm
    have hl (x : Y) : |φ x| ≤ |c| := by
      unfold φ
      by_cases hx : x ∈ A <;> simp [hx]
    have he (x : Y) : p x * φ x = c * f x := by
      by_cases hx : x ∈ A <;> simp [φ,f,hx,mul_comm]
    have hv (x : Y) : q x * Real.exp (φ x) = q x := by
      by_cases hx : x ∈ A
      · simp [show q x = 0 from hx]
      · simp [φ,hx]
    have hu := h φ hf ⟨|c|,hl⟩
    simpa only [entropyTest,he,hv,integral_const_mul,hq.mass,add_sub_cancel_right] using hu
  have hz : ∫ x, f x ∂m = 0 := by
    by_contra hh
    have hv := hb ((B+1) / (∫ x, f x ∂m))
    rw [div_mul_cancel₀ _ hh] at hv
    linarith
  refine ⟨hp.measurable,hq.measurable,hp.ae_nonneg,hq.ae_nonneg,hp.mass,hq.mass,?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with x hx
  intro hqz
  exact (indicator_of_mem (show x ∈ A from hqz) p).symm.trans hx

theorem ratio_test (h : DominatedDensities m p q) (φ : Y → ℝ) :
    entropyTest (lawOfDensity m q) (fun x => p x / q x) (fun _ => 1) φ =
      entropyTest m p q φ := by
  rw [entropyTest, entropyTest, h.ratio_pair]
  simp only [one_mul, density_integral h.right h.nonneg']

theorem test_of_kl (hp : Density m p) (hq : Density m q) (h : densityKL m p q ≠ ∞)
    (hm : Measurable φ) (hb : ∃ C, ∀ x, |φ x| ≤ C) :
    entropyTest m p q φ ≤ (densityKL m p q).toReal := by
  have hd := dominated_of_finite hp hq h
  haveI := hq.probability
  have hi := (hd.ratio_integrable _).mpr (hd.formula.1.mp h)
  rw [← ratio_test hd,hd.formula.2,← hd.ratio_pair (fun x => Real.log (p x / q x))]
  have ht := entropyTest_le hd.ratio_nonneg
    (q := fun _ => 1) (ae_of_all _ fun _ => zero_lt_one)
    hd.ratio_mass (by simp) (by simpa only [div_one] using hi) hm hb
  simpa only [div_one] using ht

theorem kl_of_tests (hp : Density m p) (hq : Density m q)
    (h : ∀ φ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) → entropyTest m p q φ ≤ B) :
    densityKL m p q ≠ ∞ ∧ (densityKL m p q).toReal ≤ B := by
  have hd := dominated_of_tests hp hq h
  haveI := hq.probability
  have ht := entropy_of_test_bound (B := B) hd.ratio_nonneg
    (q := fun _ => 1) (ae_of_all _ fun _ => zero_lt_one)
    hd.ratio_mass (by simp) (hp.measurable.div hq.measurable) measurable_const
    (fun φ hm hb => (ratio_test hd φ).le.trans (h φ hm hb))
  rw [hd.formula.1,hd.formula.2,← hd.ratio_pair (fun x => Real.log (p x / q x)),
    ← hd.ratio_integrable (fun x => Real.log (p x / q x))]
  simpa only [div_one] using ht

end
end JabinWang.JFA
