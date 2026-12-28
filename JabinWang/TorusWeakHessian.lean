import JabinWang.TorusWeakProduct
import JabinWang.CurvatureRates

/-!
# Canonical first and second derivatives of a weakly twice differentiable slice
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

/-- A row-wise Hessian. All derivative witnesses are weak derivatives
on the periodic cover. No regularity in time enters this definition. -/
structure TorusWeakHessian (u : Cell d → ℝ) (s : Fin d → Cell d → ℝ)
    (H : Fin d → Fin d → Cell d → ℝ) : Prop where
  gradient : TorusW11 u s
  rows : ∀ j, TorusW11 (s j) (H j)

theorem TorusW11.canonical (hw : TorusW11 (r t) s) :
    TorusW11 (r t) (canonicalGrad r t) := by
  refine hw.congr_ae (ae_eq_refl _) hw.periodic
    (fun j => (SingularFlow.canonical_gradient hw j).symm) ?_
  intro j a
  exact WeakPartial.partialVersion_periodic (F := r) (s := t) (hw.cover_partial j)
    hw.locally_integrable (hw.periodic_grad j a)

/-- The Hessian in the library uses the lexicographic flattening of
the two coordinate indices. -/
noncomputable def hessianRows (r : ℝ → Cell d → ℝ) (t : ℝ) (j i : Fin d) :=
  canonicalHess r t (finProdFinEquiv (j,i))

namespace TorusWeakHessian

theorem selected_row (hw : TorusWeakHessian (r t) s H) (j) :
    TorusW11 (canonicalGrad r t j) (H j) :=
  (hw.rows j).congr_ae (SingularFlow.canonical_gradient hw.gradient j).symm
    (hw.gradient.canonical.periodic_grad j) (fun _ => ae_eq_refl _) (hw.rows j).periodic_grad

theorem row_eq (r : ℝ → Cell d → ℝ) (t : ℝ) (j : Fin d) :
    hessianRows r t j = canonicalGrad (fun q => canonicalGrad r q j) t := by
  funext i
  simp only [hessianRows,canonicalHess,Equiv.symm_apply_apply,canonicalGrad]

theorem hessian_ae (hw : TorusWeakHessian (r t) s H) (j i : Fin d) :
    hessianRows r t j i =ᵐ[volume] H j i := by
  rw [row_eq]
  exact SingularFlow.canonical_gradient (r := fun q => canonicalGrad r q j)
    (hw.selected_row j) i

theorem canonical (hw : TorusWeakHessian (r t) s H) :
    TorusWeakHessian (r t) (canonicalGrad r t) (hessianRows r t) := by
  refine ⟨hw.gradient.canonical,fun j => ?_⟩
  rw [row_eq]
  exact TorusW11.canonical (r := fun q => canonicalGrad r q j) (hw.selected_row j)

end TorusWeakHessian
end JabinWang
