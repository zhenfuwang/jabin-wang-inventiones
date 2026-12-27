import JabinWang.ExistenceState
import JabinWang.ExistenceSigned

/-!
# Uniform integrability from two scalar costs

The entropy controls the mass on small sets. A second application
of the same argument with the quadratic support controls each
component of the gradient.
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {J : Type*} {l : Filter ι} {u : ι → Trial μ J} {B : ℝ}

namespace Trial

theorem density_bound (v : Trial μ J) (S : Set Ω) (R : ℝ) :
    (∫ x in S, v.p x ∂μ) * R ≤ (∫ x, v.H x ∂μ) + μ.real S * Real.exp R := by
  rw [← integral_mul_const, ← smul_eq_mul, ← setIntegral_const]
  have hi : IntegrableOn (fun _ => Real.exp R) S μ := integrable_const _
  refine le_trans ?_ (add_le_add_right
    (setIntegral_le_integral (s := S) v.entropy (ae_of_all _ v.H_nonneg)) _)
  rw [← integral_add v.entropy.integrableOn hi]
  refine integral_mono (v.mass.integrableOn.mul_const R) (v.entropy.integrableOn.add hi) ?_
  intro x
  change v.p x * R ≤ Existence.entropy (v.p x) + Real.exp R
  linarith only [entropy_support (v.nonneg x) R]

omit [IsFiniteMeasure μ] in
theorem field_bound (v : Trial μ J) (S : Set Ω) (j : J) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in S, |v.w j x| ∂μ) * R ≤ (∫ x, v.I j x ∂μ) + (∫ x in S, v.p x ∂μ) * R ^ 2 := by
  have hi : IntegrableOn (fun x => v.p x * R ^ 2) S μ := v.mass.integrableOn.mul_const _
  rw [← integral_mul_const, ← integral_mul_const]
  refine le_trans ?_ (add_le_add_right
    (setIntegral_le_integral (s := S) (v.action j) (ae_of_all _ (v.I_nonneg j))) _)
  rw [← integral_add (v.action j).integrableOn hi]
  refine integral_mono ((v.current j).abs.integrableOn.mul_const R)
    ((v.action j).integrableOn.add hi) ?_
  intro x
  exact (mul_le_mul_of_nonneg_left (show R ≤ 2 * R by linarith) (abs_nonneg _)).trans
    (abs_bound (v.positive x) (v.w j x) R)

end Trial

structure Control (l : Filter ι) (u : ι → Trial μ J) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  mass : ∀ᶠ i in l, (∫ x, (u i).p x ∂μ) ≤ B
  entropy : ∀ᶠ i in l, (∫ x, (u i).H x ∂μ) ≤ B
  action : ∀ j, ∀ᶠ i in l, (∫ x, (u i).I j x ∂μ) ≤ B

namespace Control

theorem small_density (h : Control l u B) : SmallSets μ l (fun i => (u i).p) := by
  intro ε hε
  let R := (B + 1) / ε
  have hr : 0 < R := div_pos (by linarith [h.nonneg]) hε
  refine ⟨1 / Real.exp R, by positivity, fun S _ hs => ?_⟩
  filter_upwards [h.entropy] with i hi
  rw [← mul_le_mul_iff_left₀ hr, show ε * R = B + 1 from mul_div_cancel₀ _ hε.ne']
  exact ((u i).density_bound S R).trans
    (add_le_add hi ((lt_div_iff₀ (Real.exp_pos _)).mp hs).le)

theorem small_field (h : Control l u B) (j : J) :
    SmallSets μ l (fun i x => |(u i).w j x|) := by
  intro ε hε
  let R := (B + 1) / ε
  have hr : 0 < R := div_pos (by linarith [h.nonneg]) hε
  obtain ⟨δ, hδ, hu⟩ := h.small_density (1 / R ^ 2) (by positivity)
  refine ⟨δ, hδ, fun S hS hs => ?_⟩
  filter_upwards [h.action j, hu S hS hs] with i hi hsmall
  rw [← mul_le_mul_iff_left₀ hr, show ε * R = B + 1 from mul_div_cancel₀ _ hε.ne']
  exact ((u i).field_bound S j R hr.le).trans
    (add_le_add hi ((le_div_iff₀ (sq_pos_of_pos hr)).mp hsmall))

omit [IsFiniteMeasure μ] in
theorem field_mass (h : Control l u B) (j : J) :
    ∀ᶠ i in l, (∫ x, |(u i).w j x| ∂μ) ≤ B + B := by
  filter_upwards [h.mass, h.action j] with i hi ha
  have he := (u i).field_bound univ j 1 zero_le_one
  simp only [setIntegral_univ, mul_one, one_pow] at he
  exact he.trans (add_le_add ha hi)

end Control

end JabinWang.Existence
