import JabinWang.PeriodicParts
import JabinWang.PeriodizedTest

/-!
# Spatial Sobolev data tested on the torus

Only the density is fixed across times. On each good slice the gradient
and Hessian may be chosen independently, using periodic tests on the cell.
-/

namespace JabinWang
open MeasureTheory
open scoped ContDiff

variable {d : ℕ} {f g : Cell d → ℝ} {M : ℝ} {j : Fin d}

/-- Weak differentiation along one coordinate of the torus. -/
def TorusPartial (f g : Cell d → ℝ) (j : Fin d) : Prop :=
  ∀ ψ, PeriodicTest ψ → (∫ x, g x * ψ x ∂torusVolume d) =
    -(∫ x, f x * cellPartial j ψ x ∂torusVolume d)

/-- Periodization and mollification give the two directions of the
equivalence with weak differentiation on the Euclidean cover. -/
theorem torusPartial_iff (hf : CellLp f M) (hg : CellLp g M) :
    TorusPartial f g j ↔ WeakPartial volume f g (Pi.single j 1) := by
  refine ⟨fun h ψ hψ hs => ?_, fun h _ => weak_partial_cell hf hg h⟩
  have hd : ContDiff ℝ ∞ (cellPartial j ψ) :=
    (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hc : HasCompactSupport (cellPartial j ψ) := hs.fderiv_apply ℝ _
  change (∫ x, f x * cellPartial j ψ x) = -∫ x, g x * ψ x
  rw [periodized_pairing hd hc f hf.periodic hf.first.1,
    periodized_pairing hψ hs g hg.periodic hg.first.1,
    h _ (periodized_smooth hψ hs), cellPartial_periodized hψ hs, neg_neg]

/-- A common componentwise bound in W^{2,p} on a single cell, with p = d + 1. -/
def TorusSobolev (f : Cell d → ℝ) (M : ℝ) : Prop :=
  CellLp f M ∧ ∃ (g : Fin d → Cell d → ℝ) (H : Fin (d * d) → Cell d → ℝ),
    (∀ j, CellLp (g j) M ∧ TorusPartial f (g j) j) ∧
    ∀ k, let j := finProdFinEquiv.symm k
         CellLp (H k) M ∧ TorusPartial (g j.1) (H k) j.2

theorem torusSobolev_iff :
    TorusSobolev f M ↔ ∃ D, SpatialSobolev f D M := by
  constructor
  · rintro ⟨hf, g, H, hg, hH⟩
    refine ⟨⟨0, 0, g, H⟩, hf, fun j => (hg j).1, fun k => (hH k).1,
      fun j => (torusPartial_iff hf (hg j).1).mp (hg j).2, fun k => ?_⟩
    exact (torusPartial_iff (hg _).1 (hH k).1).mp (hH k).2
  · rintro ⟨D, h⟩
    exact ⟨h.density, D.grad, D.hess,
      fun j => ⟨h.grad j, (torusPartial_iff h.density (h.grad j)).mpr (h.weak.1 j)⟩,
      fun k => ⟨h.hess k, (torusPartial_iff (h.grad _) (h.hess k)).mpr (h.weak.2 k)⟩⟩

end JabinWang
