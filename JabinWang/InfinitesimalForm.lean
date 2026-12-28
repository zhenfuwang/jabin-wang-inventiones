import JabinWang.FormTails

/-!
# Infinitesimal form bounds and approximation by bounded potentials
-/

namespace JabinWang

open MeasureTheory Set Filter Real Finset EnergyTest
open scoped ENNReal Topology ContDiff

noncomputable section

variable {d : ℕ} {φ k g : Cell d → ℝ} {a b A B C ε δ : ℝ}

/-- The coefficient of the Dirichlet energy can be arbitrarily small.
The coefficient of the L² term may depend on this choice. -/
structure InfinitesimalForm (k : Cell d → ℝ) : Prop where
  integrable : Integrable k (torusVolume d)
  test : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ φ, PeriodicTest φ →
    (∫ x, |k x| * φ x ^ 2 ∂torusVolume d) ≤
      ε * cost φ + B * (∫ x, φ x ^ 2 ∂torusVolume d)

theorem EnergyTest.square_le_cost (hφ : PeriodicTest φ) :
    (∫ x, φ x ^ 2 ∂torusVolume d) ≤ cost φ :=
  integral_mono (square_test hφ).integrable (energy_integrable hφ)
    (fun x => le_add_of_nonneg_right (lengthSq_nonneg _ x))

theorem InfinitesimalForm.multiplier (h : InfinitesimalForm k) : FormMultiplier k := by
  obtain ⟨B,hB,hb⟩ := h.test 1 one_pos
  refine ⟨1+B,by positivity,h.integrable,fun φ hφ => (hb _ hφ).trans ?_⟩
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (square_le_cost hφ) hB)

theorem FormApproximable.infinitesimal (h : FormApproximable k) : InfinitesimalForm k := by
  have hi := h.multiplier.choose_spec.integrable
  refine ⟨hi,fun ε hε => ?_⟩
  obtain ⟨u,_,_,⟨M,hM⟩,hu⟩ := h ε hε
  refine ⟨M,(norm_nonneg _).trans (hM 0),fun φ hφ =>
    le_trans ?_ (add_le_add (hu.test _ hφ) le_rfl)⟩
  have hv := square_test hφ
  have hj := hv.integrable_mul_right hu.integrable.abs
  rw [← integral_const_mul,← integral_add hj (hv.integrable.const_mul M)]
  refine integral_mono (hv.integrable_mul_right hi.abs) (hj.add (hv.integrable.const_mul M)) ?_
  intro x
  dsimp only
  rw [← add_mul]
  have hx := abs_add_le (k x - u x) (u x)
  rw [sub_add_cancel] at hx
  exact mul_le_mul_of_nonneg_right (hx.trans (add_le_add le_rfl (hM x))) (sq_nonneg _)

theorem InfinitesimalForm.mono (h : InfinitesimalForm k)
    (hm : AEStronglyMeasurable g (torusVolume d)) (he : ∀ᵐ x ∂torusVolume d, |g x| ≤ |k x|) :
    InfinitesimalForm g := by
  have hi := h.integrable.mono hm he
  refine ⟨hi,fun ε hε => ?_⟩
  obtain ⟨B,hB,hb⟩ := h.test ε hε
  refine ⟨B,hB,fun φ hφ => le_trans ?_ (hb _ hφ)⟩
  exact integral_mono_ae ((square_test hφ).integrable_mul_right hi.abs)
    ((square_test hφ).integrable_mul_right h.integrable.abs)
    (he.mono fun _ hx => mul_le_mul_of_nonneg_right hx (sq_nonneg _))

end

end JabinWang
