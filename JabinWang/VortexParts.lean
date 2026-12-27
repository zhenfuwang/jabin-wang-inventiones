import JabinWang.VortexCircle
import JabinWang.TorusSobolev

/-!
# Integration by parts across the seam of the centered square

Along each coordinate line the values at the two ends must agree.
Equality of derivatives there is unnecessary. Exceptional transverse
lines are allowed, in particular the single line through a vortex.
-/

namespace JabinWang.Vortex
open MeasureTheory Real Set

theorem centered_parts {u v φ g : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt u (v s) s) (hv : Continuous v)
    (he : u (-(1 / 2)) = u (1 / 2))
    (hφ : ∀ s, HasDerivAt φ (g s) s) (hg : Continuous g)
    (hp : Function.Periodic φ 1) (hq : Function.Periodic g 1) :
    (∫ s in Ico (0 : ℝ) 1, v (centered s) * φ s) =
      -(∫ s in Ico (0 : ℝ) 1, u (centered s) * g s) := by
  have h₁ : Function.Periodic (fun s => v (centered s) * φ s) 1 := by
    intro s
    simp only [centered_one s, hp s]
  have h₂ : Function.Periodic (fun s => u (centered s) * g s) 1 := by
    intro s
    simp only [centered_one s, hq s]
  have hrewrite (f k : ℝ → ℝ) :
      (∫ s in Ico (-(1 / 2) : ℝ) (1 / 2), f (centered s) * k s) =
        ∫ s in (-(1 / 2) : ℝ)..(1 / 2), f s * k s := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← restrict_Ico_eq_restrict_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    rw [centered_eq hs]
  have hφe : φ (-(1 / 2)) = φ (1 / 2) := by
    simpa only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using (hp (-(1 / 2))).symm
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt
  rw [integral_centered h₁, integral_centered h₂, hrewrite, hrewrite,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu.continuousOn hc.continuousOn
      (fun s _ => hd s) (fun s _ => hφ s) (hv.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    he, hφe, sub_self, zero_sub, neg_neg]

variable {n : ℕ} {φ f g : Cell (n + 1) → ℝ}

theorem test_on_circle (hφ : PeriodicTest φ) (j : Fin (n + 1)) (y : Cell n) :
    Function.Periodic (fun s => φ (j.insertNth (α := fun _ => ℝ) s y)) 1 := by
  intro s
  let b : Fin (n + 1) → ℤ := Pi.single j 1
  have he : j.insertNth (α := fun _ => ℝ) (s + 1) y =
      j.insertNth (α := fun _ => ℝ) s y + (fun l => (b l : ℝ)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [b]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [b, Fin.succAbove_ne]
  dsimp only
  rw [he, hφ.2 b]

theorem partial_of_sections (j : Fin (n + 1))
    (hf : Integrable f (torusVolume (n + 1))) (hg : Integrable g (torusVolume (n + 1)))
    (hs : ∀ᵐ y ∂torusVolume n, ∃ u v : ℝ → ℝ, (∀ s, HasDerivAt u (v s) s) ∧
      Continuous v ∧ u (-(1 / 2)) = u (1 / 2) ∧
      (∀ s, f (j.insertNth (α := fun _ => ℝ) s y) = u (centered s)) ∧
      (∀ s, g (j.insertNth (α := fun _ => ℝ) s y) = v (centered s))) :
    TorusPartial f g j := by
  intro φ hφ
  rw [torus_integral_coord (hφ.integrable_mul_right hg) j,
    torus_integral_coord ((hφ.partial j).integrable_mul_right hf) j, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hs] with y hy
  obtain ⟨u, v, hd, hv, he, hu, hg'⟩ := hy
  obtain ⟨hdφ, hc, _⟩ := hφ.coord_line j y
  simp only [hu, hg']
  exact centered_parts hd hv he hdφ hc (test_on_circle hφ j y) (test_on_circle (hφ.partial j) j y)

end JabinWang.Vortex
