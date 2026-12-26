import JabinWang.SingularReference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Integrability from periodic drift tests

Two tests per coordinate suffice to recover the corresponding component
of the external field. Sine and cosine give complementary derivatives,
so the recovery uses only bounded multipliers. This works for the cell
measure and for any particle law with a measurable position map.
-/

namespace JabinWang
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The external drift term in every smooth periodic weak test is integrable. -/
def ExternalTests (μ : Measure Ω) (π : Ω → Cell d) (F : Cell d → E) (e : Fin d → E) : Prop :=
  ∀ φ, PeriodicTest φ →
    Integrable (fun z => ∑ j, ⟪F (π z), e j⟫ * cellPartial j φ (π z)) μ

variable {μ : Measure Ω} {π : Ω → Cell d} {F : Cell d → E} {e : Fin d → E}

/-- A basis expansion gives the norm comparison required to pass from
the coordinates to the whole drift. -/
theorem norm_le_sum_abs_inner_of_expansion (he : Orthonormal ℝ e)
    (hb : ∀ v : E, v = ∑ j, ⟪v, e j⟫ • e j) (v : E) :
    ‖v‖ ≤ ∑ j, |⟪v, e j⟫| := by
  calc
    ‖v‖ = ‖∑ j, ⟪v, e j⟫ • e j‖ := congrArg norm (hb v)
    _ ≤ ∑ j, ‖⟪v, e j⟫ • e j‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, he.norm_eq_one]

private theorem test_sine (k : Fin d) :
    PeriodicTest (fun x : Cell d => Real.sin (x k * (2 * Real.pi))) := by
  refine ⟨by fun_prop, fun b x => ?_⟩
  simp only [Pi.add_apply, add_mul, Real.sin_add_int_mul_two_pi]

private theorem test_cosine (k : Fin d) :
    PeriodicTest (fun x : Cell d => Real.cos (x k * (2 * Real.pi))) := by
  refine ⟨by fun_prop, fun b x => ?_⟩
  simp only [Pi.add_apply, add_mul, Real.cos_add_int_mul_two_pi]

private theorem test_sine_action (v : E) (e : Fin d → E) (k : Fin d) (x : Cell d) :
    (∑ j, ⟪v, e j⟫ * cellPartial j (fun y => Real.sin (y k * (2 * Real.pi))) x) =
      ⟪v, e k⟫ * (Real.cos (x k * (2 * Real.pi)) * (2 * Real.pi)) := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) k x).mul_const (2 * Real.pi)).sin
  simp [cellPartial, hd.fderiv, Pi.single_apply]

private theorem test_cosine_action (v : E) (e : Fin d → E) (k : Fin d) (x : Cell d) :
    (∑ j, ⟪v, e j⟫ * cellPartial j (fun y => Real.cos (y k * (2 * Real.pi))) x) =
      ⟪v, e k⟫ * (-Real.sin (x k * (2 * Real.pi)) * (2 * Real.pi)) := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) k x).mul_const (2 * Real.pi)).cos
  simp [cellPartial, hd.fderiv, Pi.single_apply]

/-- The sine and cosine tests recover each component by the identity
`sin² + cos² = 1`. No finiteness of the underlying measure is needed. -/
private theorem integrable_inner_of_trig (hπ : Measurable π) (k : Fin d)
    (hsin : Integrable (fun z => ∑ j, ⟪F (π z), e j⟫ *
      cellPartial j (fun x => Real.sin (x k * (2 * Real.pi))) (π z)) μ)
    (hcos : Integrable (fun z => ∑ j, ⟪F (π z), e j⟫ *
      cellPartial j (fun x => Real.cos (x k * (2 * Real.pi))) (π z)) μ) :
    Integrable (fun z => ⟪F (π z), e k⟫) μ := by
  let t := fun z => π z k * (2 * Real.pi)
  have ht : Measurable t := ((measurable_pi_apply k).comp hπ).mul_const _
  have hs := hsin.bdd_mul
    (Real.continuous_cos.measurable.comp ht).aestronglyMeasurable
    ⟨1, fun z => Real.abs_cos_le_one (t z)⟩
  have hc := hcos.bdd_mul
    (Real.continuous_sin.measurable.comp ht).aestronglyMeasurable
    ⟨1, fun z => Real.abs_sin_le_one (t z)⟩
  refine ((hs.sub hc).div_const (2 * Real.pi)).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply, Function.comp_apply, test_sine_action, test_cosine_action]
  apply (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mpr
  dsimp [t]
  linear_combination ⟪F (π z), e k⟫ * (2 * Real.pi) * Real.sin_sq_add_cos_sq (π z k * (2 * Real.pi))

/-- Periodic tests detect integrability of each drift component. -/
theorem ExternalTests.integrable_inner (h : ExternalTests μ π F e)
    (hπ : Measurable π) (k : Fin d) : Integrable (fun z => ⟪F (π z), e k⟫) μ :=
  integrable_inner_of_trig hπ k (h _ (test_sine k)) (h _ (test_cosine k))

/-- The drift norm is integrable whenever the tests control all components. -/
theorem ExternalTests.integrable_norm (h : ExternalTests μ π F e)
    (hπ : Measurable π) (hF : StronglyMeasurable F)
    (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|) :
    Integrable (fun z => ‖F (π z)‖) μ := by
  have hi := integrable_finset_sum Finset.univ fun j _ => (h.integrable_inner hπ j).abs
  refine hi.mono' (hF.comp_measurable hπ).norm.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by simpa only [norm_norm] using hn (F (π z))

private theorem integrable_inner_test (hπ : Measurable π) {φ : Cell d → ℝ}
    (hφ : PeriodicTest φ) {j : Fin d} (hj : Integrable (fun z => ⟪F (π z), e j⟫) μ) :
    Integrable (fun z => ⟪F (π z), e j⟫ * cellPartial j φ (π z)) μ := by
  obtain ⟨B, hb⟩ := (hφ.partial j).bounded
  simpa only [Function.comp_apply, mul_comm] using hj.bdd_mul
    ((hφ.partial j).1.continuous.measurable.comp hπ).aestronglyMeasurable
    ⟨B, fun z => hb (π z)⟩

/-- Conversely each component of a tested drift is integrable, so the
sum in the weak equation may be taken outside the integral. -/
theorem ExternalTests.integrable_term (h : ExternalTests μ π F e) (hπ : Measurable π)
    {φ : Cell d → ℝ} (hφ : PeriodicTest φ) (j : Fin d) :
    Integrable (fun z => ⟪F (π z), e j⟫ * cellPartial j φ (π z)) μ :=
  integrable_inner_test hπ hφ (h.integrable_inner hπ j)

/-- The exceptional set may initially depend on the test. Intersect
only the full-measure sets for the two coordinate tests per direction,
then recover integrability for all smooth tests at once. -/
theorem externalTests_of_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {m : α → Measure Ω} (hπ : Measurable π)
    (h : ∀ φ, PeriodicTest φ → ∀ᵐ s ∂ν, Integrable
      (fun z => ∑ j, ⟪F (π z), e j⟫ * cellPartial j φ (π z)) (m s)) :
    ∀ᵐ s ∂ν, ExternalTests (m s) π F e := by
  have hi (k : Fin d) : ∀ᵐ s ∂ν, Integrable (fun z => ⟪F (π z), e k⟫) (m s) := by
    filter_upwards [h _ (test_sine k), h _ (test_cosine k)] with s hs hc
    exact integrable_inner_of_trig hπ k hs hc
  filter_upwards [ae_all_iff.mpr hi] with s hs
  exact fun φ hφ => integrable_finset_sum Finset.univ fun j _ =>
    integrable_inner_test hπ hφ (hs j)

/-- Componentwise integrability of the terms in the weak divergence
formula supplies the external tests on the cell. -/
theorem ExternalTests.of_divergence
    (hi : ∀ φ, PeriodicTest φ → ∀ j, Integrable
      (fun x => ⟪F x, e j⟫ * cellPartial j φ x) (torusVolume d)) :
    ExternalTests (torusVolume d) id F e :=
  fun φ hφ => integrable_finset_sum Finset.univ fun j _ => hi φ hφ j

/-- The weak divergence identity with a single integrable drift pairing. -/
theorem ExternalField.divergence_test {f : Cell d → ℝ} {D : ℝ}
    (hF : ExternalField F f e D) (h : ExternalTests (torusVolume d) id F e)
    {φ : Cell d → ℝ} (hφ : PeriodicTest φ) :
    (∫ x, f x * φ x ∂torusVolume d) =
      -(∫ x, ∑ j, ⟪F x, e j⟫ * cellPartial j φ x ∂torusVolume d) := by
  rw [hF.divergence φ hφ]
  exact congrArg Neg.neg
    (integral_finset_sum Finset.univ (fun j _ => h.integrable_term measurable_id hφ j)).symm

/-- The distributional divergence of the periodic external field,
including integrability of the drift action in the weak identity. -/
structure DistributionalDivergence (F : Cell d → E) (f : Cell d → ℝ)
    (e : Fin d → E) (D : ℝ) : Prop where
  measurable : StronglyMeasurable F
  periodic : ∀ b : Fin d → ℤ, Function.Periodic F (fun j => (b j : ℝ))
  div_measurable : Measurable f
  div_bound : ∀ᵐ x ∂volume, |f x| ≤ D
  divergence : ∀ φ, PeriodicTest φ →
    Integrable (fun x => ∑ j, ⟪F x, e j⟫ * cellPartial j φ x) (torusVolume d) ∧
    (∫ x, f x * φ x ∂torusVolume d) =
      -(∫ x, ∑ j, ⟪F x, e j⟫ * cellPartial j φ x ∂torusVolume d)

theorem DistributionalDivergence.tests {f : Cell d → ℝ} {D : ℝ}
    (h : DistributionalDivergence F f e D) : ExternalTests (torusVolume d) id F e :=
  fun φ hφ => (h.divergence φ hφ).1

theorem DistributionalDivergence.externalField {f : Cell d → ℝ} {D : ℝ}
    (h : DistributionalDivergence F f e D) : ExternalField F f e D := by
  refine ⟨h.measurable, h.periodic, h.div_measurable, h.div_bound, fun φ hφ => ?_⟩
  rw [(h.divergence φ hφ).2]
  exact congrArg Neg.neg
    (integral_finset_sum Finset.univ (fun j _ => h.tests.integrable_term measurable_id hφ j))

/-- Periodicity carries cell integrability to the full spatial cover. -/
theorem ExternalField.locallyIntegrable_norm {f : Cell d → ℝ} {D : ℝ}
    (hF : ExternalField F f e D) (h : ExternalTests (torusVolume d) id F e)
    (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|) :
    LocallyIntegrable (fun x => ‖F x‖) volume :=
  periodic_locallyIntegrable (fun b x => congrArg norm (hF.periodic b x))
    (h.integrable_norm measurable_id hF.measurable hn)

end JabinWang
