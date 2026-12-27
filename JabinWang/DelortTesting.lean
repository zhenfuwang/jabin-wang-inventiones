import JabinWang.DelortPair

/-!
# The antisymmetric pairing introduced before (15)

The difference of the test and its transpose cancels the singularity.
This defines the tested interaction directly on a two-point law.
Exchange symmetry is used only for agreement with the original integral
when that integral is absolutely convergent.
-/

namespace JabinWang.Inviscid
open MeasureTheory

variable {d : ℕ} {K : Fin d → Cell d → ℝ} {A B : ℝ}
  {π : Measure (Cell d × Cell d)} {φ : Cell d × Cell d → ℝ}

noncomputable def delortTest (K : Fin d → Cell d → ℝ) (j : Fin d)
    (φ : Cell d × Cell d → ℝ) (p : Cell d × Cell d) :=
  K j (p.1 - p.2) * (φ p - φ p.swap) / 2

theorem OddVelocity.test_bound (h : OddVelocity K A) (j : Fin d) (hB : 0 ≤ B)
    (hφ : ∀ p : Cell d × Cell d, |φ p - φ p.swap| ≤ B * ‖torusPoint (p.1 - p.2)‖)
    (p : Cell d × Cell d) :
    |delortTest K j φ p| ≤ A * B / 2 := by
  rw [delortTest, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
  refine div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hφ p) (abs_nonneg _)).trans ?_) zero_le_two
  rw [mul_comm B, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.size _ _) hB

theorem OddVelocity.action [IsProbabilityMeasure π] (h : OddVelocity K A) (j : Fin d)
    (hk : Measurable (K j)) (hm : Measurable φ) (hB : 0 ≤ B)
    (hφ : ∀ p : Cell d × Cell d, |φ p - φ p.swap| ≤ B * ‖torusPoint (p.1 - p.2)‖) :
    Integrable (delortTest K j φ) π ∧ |∫ p, delortTest K j φ p ∂π| ≤ A * B / 2 := by
  have hb : ∀ᵐ p ∂π, ‖delortTest K j φ p‖ ≤ A * B / 2 := ae_of_all _ (h.test_bound j hB hφ)
  have ht : Measurable (delortTest K j φ) :=
    ((hk.comp (measurable_fst.sub measurable_snd)).mul (hm.sub (hm.comp measurable_swap))).div_const _
  refine ⟨(integrable_const _).mono' ht.aestronglyMeasurable hb, ?_⟩
  simpa using norm_integral_le_of_norm_le_const hb

theorem OddVelocity.action_eq (h : OddVelocity K A) (j : Fin d)
    (hs : π.map Prod.swap = π)
    (hi : Integrable (fun p => K j (p.1 - p.2) * φ p) π) :
    (∫ p, delortTest K j φ p ∂π) = ∫ p, K j (p.1 - p.2) * φ p ∂π := by
  let ψ (p : Cell d × Cell d) := K j (p.1 - p.2) * φ p
  have hu : Integrable ψ (π.map Prod.swap) := by rw [hs]; exact hi
  have hv := (integrable_map_measure hu.aestronglyMeasurable measurable_swap.aemeasurable).mp hu
  have ht : (∫ p, ψ (Prod.swap p) ∂π) = ∫ p, ψ p ∂π := by
    rw [← integral_map measurable_swap.aemeasurable hu.aestronglyMeasurable, hs]
  have he (p) : delortTest K j φ p = (ψ p + ψ (Prod.swap p)) / 2 := by
    have hk : K j (p.2 - p.1) = -K j (p.1 - p.2) := by rw [← h.odd, neg_sub]
    simp only [delortTest, ψ, Prod.fst_swap, Prod.snd_swap, hk]
    ring
  change (∫ p, delortTest K j φ p ∂π) = ∫ p, ψ p ∂π
  change Integrable ψ π at hi
  change Integrable (fun p => ψ (Prod.swap p)) π at hv
  simp_rw [he]
  rw [integral_div, integral_add hi hv, ht]
  ring

end JabinWang.Inviscid
