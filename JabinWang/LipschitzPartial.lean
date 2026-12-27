import JabinWang.TorusSobolev
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Periodic Lipschitz potentials

Rademacher's theorem identifies the totalized Fréchet derivatives with
the weak derivatives on the Euclidean cover. Passing to the unit cell
then gives periodic integration by parts, including at corners of a
Lipschitz potential.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

variable {d : ℕ} {f : Cell d → ℝ} {C : ℝ≥0}

theorem lipschitz_weak_partial (h : LipschitzWith C f) (j : Fin d) :
    WeakPartial volume f (cellPartial j f) (Pi.single j 1) := by
  intro φ hφ hc
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  have hd : ∀ᵐ x ∂volume, DifferentiableAt ℝ f x := h.ae_differentiableAt
  have he : (∫ x, cellPartial j f x * φ x) =
      ∫ x, lineDeriv ℝ f x (Pi.single j 1) * φ x := by
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx.lineDeriv_eq_fderiv, cellPartial]
  rw [he, h.integral_lineDeriv_mul_eq hL hc, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg, neg_mul, neg_neg, mul_comm]

theorem lipschitz_partial_bound (h : LipschitzWith C f) (j : Fin d) (x : Cell d) :
    |cellPartial j f x| ≤ C := by
  rw [← Real.norm_eq_abs]
  have he := (fderiv ℝ f x).le_opNorm (Pi.single j 1)
  rw [Pi.norm_single, norm_one, mul_one] at he
  exact he.trans (norm_fderiv_le_of_lipschitz ℝ h)

theorem cellPartial_periodic
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun l => (b l : ℝ))) (j : Fin d) (b : Fin d → ℤ) :
    Function.Periodic (cellPartial j f) (fun l => (b l : ℝ)) := by
  intro x
  unfold cellPartial
  rw [← fderiv_comp_add_right, show (fun y => f (y + fun l => (b l : ℝ))) = f from funext (hp b)]

theorem ae_cell_norm_le (d : ℕ) : ∀ᵐ x ∂torusVolume d, ‖x‖ ≤ 1 := by
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin d =>
    (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1)))] with x hx
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hx j trivial).1]
  exact (hx j trivial).2.le

theorem lipschitz_oscillation (h : LipschitzWith C f) :
    ∀ᵐ x ∂torusVolume d, |f x - f 0| ≤ C := by
  filter_upwards [ae_cell_norm_le d] with x hx
  rw [← Real.dist_eq]
  exact (h.dist_le_mul x 0).trans (mul_le_of_le_one_right C.coe_nonneg (by simpa using hx))

theorem lipschitz_torus_partial (h : LipschitzWith C f)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun l => (b l : ℝ))) (j : Fin d) :
    TorusPartial f (cellPartial j f) j := by
  let p : ℝ≥0∞ := ((d + 1 : ℕ) : ℝ≥0∞)
  have hm := measurable_fderiv_apply_const ℝ f (Pi.single j 1)
  have hf : MemLp f p (torusVolume d) := by
    refine (memLp_top_of_bound h.continuous.aestronglyMeasurable (C + |f 0| : ℝ) ?_).mono_exponent
      le_top
    filter_upwards [lipschitz_oscillation h] with x hx
    rw [Real.norm_eq_abs]
    have he := abs_add_le (f x - f 0) (f 0)
    rw [sub_add_cancel] at he
    exact he.trans (add_le_add hx le_rfl)
  have hg : MemLp (cellPartial j f) p (torusVolume d) :=
    (memLp_top_of_bound hm.aestronglyMeasurable C (ae_of_all _ (lipschitz_partial_bound h j))).mono_exponent
      le_top
  let M := max (eLpNorm f p (torusVolume d)).toReal (eLpNorm (cellPartial j f) p (torusVolume d)).toReal
  have hf' : CellLp f M := ⟨h.continuous.measurable, hp, hf, le_max_left _ _⟩
  have hg' : CellLp (cellPartial j f) M := ⟨hm, cellPartial_periodic hp j, hg, le_max_right _ _⟩
  exact (torusPartial_iff hf' hg').mpr (lipschitz_weak_partial h j)

end JabinWang
