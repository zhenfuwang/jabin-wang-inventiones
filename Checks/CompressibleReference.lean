import Checks.CompressibleSize

/-!
# Two invariant densities with unequal diffusivities

The single-particle density p is stationary at diffusivity one.
Its normalized square is stationary at diffusivity one half.
A Fourier observable distinguishes the two laws quantitatively.
-/

namespace JabinWang.Checks.Compressible
open MeasureTheory Real
open scoped ENNReal

noncomputable def reference (x : Cell 2) := (profile x * profile x) * (8 / 9)

theorem reference_test : PeriodicTest reference :=
  ⟨(profile_test.1.mul profile_test.1).mul contDiff_const,
    fun b x => by simp only [reference, profile_test.2 b x]⟩

theorem reference_lower (x : Cell 2) : 2 / 9 ≤ reference x := by
  unfold reference
  nlinarith [(profile_bounds x).1, sq_nonneg (profile x - 1 / 2)]

theorem reference_pos (x : Cell 2) : 0 < reference x :=
  lt_of_lt_of_le (by norm_num) (reference_lower x)

theorem reference_mass : ∫ x, reference x ∂torusVolume 2 = 1 := by
  have hx (x : Cell 2) : profile x * profile x =
      profile x + (profile x * cosinePotential 1 x) * (1 / 2) := by
    rw [profile_formula]
    ring
  have hi := (cosine_pair (1 : Fin 2)).test.integrable_mul_right profile_test.integrable
  simp only [reference, hx]
  rw [integral_mul_const, integral_add profile_test.integrable (hi.mul_const _),
    integral_mul_const, profile_mass, profile_expectation]
  norm_num

theorem profile_smooth (t : ℝ) : SmoothReference (fun _ => profile) t (1 / 2) :=
  ⟨profile_test.1.comp contDiff_snd, fun _ => profile_test.2,
    fun _ _ x => (profile_bounds x).1, fun _ _ => profile_mass⟩

theorem reference_smooth (t : ℝ) : SmoothReference (fun _ => reference) t (2 / 9) :=
  ⟨reference_test.1.comp contDiff_snd, fun _ => reference_test.2,
    fun _ _ => reference_lower, fun _ _ => reference_mass⟩

theorem reference_partial (j : Fin 2) (x : Cell 2) :
    cellPartial j reference x = 2 * cellPartial j profile x * profile x * (8 / 9) := by
  have hp : PeriodicTest (fun y => profile y * profile y) :=
    ⟨profile_test.1.mul profile_test.1, fun b y => by simp only [profile_test.2 b y]⟩
  have hc : PeriodicTest (fun _ : Cell 2 => (8 / 9 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  unfold reference
  rw [partial_product hp hc, partial_product profile_test profile_test]
  simp [cellPartial]
  ring

theorem reference_horizontal : cellPartial 0 reference = 0 := by
  funext x
  simp [reference_partial, profile_horizontal]

theorem reference_flux (x : Cell 2) :
    1 / 2 * cellPartial 1 reference x = vertical x * reference x := by
  rw [reference_partial, ← flux, reference]
  ring

theorem reference_expectation :
    (∫ x, reference x * cosinePotential 1 x ∂torusVolume 2) = 4 / 9 := by
  let u := fun _ : Fin 2 => (1 : ℝ) / 2
  let g := fun x => reference x * cosinePotential 1 x
  have hc := (cosine_pair (1 : Fin 2)).test
  have hg : PeriodicTest g :=
    ⟨reference_test.1.mul hc.1, fun b x => by simp only [g, reference_test.2 b x, hc.2 b x]⟩
  have ha (x : Cell 2) : cosinePotential 1 (x + u) = -cosinePotential 1 x := by
    simp only [cosinePotential, u, Pi.add_apply, show (x 1 + 1 / 2) * (2 * π) =
      x 1 * (2 * π) + π by ring, cos_add_pi]
  have he (x : Cell 2) : g x + g (x + u) = 16 / 9 * cosinePotential 1 x ^ 2 := by
    simp only [g, reference, profile_formula, ha]
    ring
  have hb := integral_add hg.integrable (hg.shift u).integrable
  simp_rw [he, integral_const_mul, cosine_second_moment, integral_cell_shift hg.2 u] at hb
  change (∫ x, g x ∂torusVolume 2) = 4 / 9
  linarith

theorem positive_entropy {N : ℕ} (hN : 0 < N) :
    ENNReal.ofReal (49 / 2592) ≤
      particleKL (torusVolume 2) (productDensity N profile) reference := by
  have h := particleKL_tensor_observation hN (ae_of_all _ fun x => (profile_pos x).le)
    profile_mass reference_pos reference_test.1.continuous.measurable reference_mass
    (cosine_pair (1 : Fin 2)).test.1.continuous.measurable (fun x => abs_cos_le_one _)
  rw [profile_expectation, reference_expectation] at h
  norm_num at h ⊢
  exact h

end JabinWang.Checks.Compressible
