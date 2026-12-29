import JabinWang.JFA.ScoreDerivative

/-!
# Spatial pairings of weak space-time limits

Projection against a bounded spatial test preserves weak convergence
in time. A uniformly vanishing error then gives equality on almost
every time slice, without differentiating the initial data.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
  {f g : Y → ℝ} {u v : ℕ → Y → ℝ}

structure WeakLimit (m : Measure Y) (u : ℕ → Y → ℝ) (f : Y → ℝ) : Prop where
  approx : ∀ n, Integrable (u n) m
  finite : Integrable f m
  weak : Weak m refinement u f

theorem WeakLimit.eq_neg [IsFiniteMeasure m] (hu : WeakLimit m u f) (hv : WeakLimit m v g)
    (h : TendstoUniformlyOn (fun n y => u n y + v n y) (fun _ => 0)
      (refinement : Filter ℕ) univ) :
    ∀ᵐ y ∂m, f y = -g y := by
  have he : ∀ᵐ y ∂m, (f + g) y = 0 := by
    apply (hu.finite.add hv.finite).ae_eq_zero_of_forall_setIntegral_eq_zero
    intro S hS _
    have hl := uniform_integral (μ := m.restrict S) (ae_of_all _ fun _ => mem_univ _)
      (fun n => ((hu.approx n).add (hv.approx n)).restrict) (integrable_zero _ _ _) h
    have hh := (hu.weak.on_set hS).add (hv.weak.on_set hS)
    simp only [Pi.add_apply, integral_zero] at hl
    have ha (n) : (∫ y in S, u n y + v n y ∂m) =
        (∫ y in S, u n y ∂m) + ∫ y in S, v n y ∂m :=
      integral_add (hu.approx n).integrableOn (hv.approx n).integrableOn
    simp_rw [ha] at hl
    simp only [Pi.add_apply,integral_add hu.finite.integrableOn hv.finite.integrableOn]
    exact tendsto_nhds_unique hh hl
  exact he.mono fun y hy => eq_neg_of_add_eq_zero_left hy

def projection (m : Measure Y) (φ : Y → ℝ) (f : ℝ × Y → ℝ) (t : ℝ) :=
  ∫ y, f (t,y) * φ y ∂m

variable [SigmaFinite m] {T : ℝ} {F : ℝ × Y → ℝ} {U : ℕ → ℝ × Y → ℝ}
    {φ : Y → ℝ} {C : ℝ}

theorem WeakLimit.project (h : WeakLimit (cylinder m T) U F)
    (hφ : Measurable φ) (hC : ∀ y, |φ y| ≤ C) :
    WeakLimit (volume.restrict (Icc 0 T)) (fun n => projection m φ (U n))
      (projection m φ F) := by
  have hi {p} (hp : Integrable p (cylinder m T)) :
      Integrable (projection m φ p) (volume.restrict (Icc 0 T)) := by
    have hf : MemLp (fun z : ℝ × Y => φ z.2) ∞ (cylinder m T) :=
      top_of_abs (hφ.comp measurable_snd) (C := C) fun _ => hC _
    have hh : Integrable (fun z => p z * φ z.2) (cylinder m T) := hp.mul_of_top_left hf
    exact hh.integral_prod_left
  refine ⟨fun n => hi (h.approx n),hi h.finite,weak_of_bounded ?_⟩
  rintro ψ hψ ⟨B,hB⟩
  let A := fun z : ℝ × Y => φ z.2 * ψ z.1
  have hA : MemLp A ∞ (cylinder m T) := by
    refine top_of_abs ((hφ.comp measurable_snd).mul (hψ.comp measurable_fst)) (C := C*B) ?_
    intro z
    rw [abs_mul]
    exact mul_le_mul (hC _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hC z.2))
  have he {p} (hp : Integrable p (cylinder m T)) :
      (∫ z, p z * A z ∂cylinder m T) =
        ∫ t, projection m φ p t * ψ t ∂volume.restrict (Icc 0 T) := by
    have hh : Integrable (fun z => p z * A z) (cylinder m T) := hp.mul_of_top_left hA
    rw [cylinder] at hh ⊢
    rw [integral_prod _ hh]
    simp only [A,projection,← mul_assoc,integral_mul_const]
  have hl := h.weak A hA
  simp_rw [he h.finite,fun n => he (h.approx n)] at hl
  exact hl

end
end JabinWang.JFA.Split
