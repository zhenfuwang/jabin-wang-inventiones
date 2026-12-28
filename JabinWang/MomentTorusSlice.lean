import JabinWang.LogDensityHessian
import JabinWang.MomentExponent
import JabinWang.MomentReference

/-!
# Canonical bounds for every spatial Sobolev exponent from score moments
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

theorem Inviscid.W1Slice.canonical_bound (h : W1Slice (r t) B C) (j) :
    ∀ᵐ x ∂torusVolume d, |canonicalGrad r t j x| ≤ C := by
  obtain ⟨s,hs,hb⟩ := h.gradient
  have he := SingularFlow.canonical_gradient hs j
  filter_upwards [ae_restrict_of_ae he,hb j] with x hx hu
  rwa [hx]

theorem TorusWeakHessian.canonical_growth (hw : TorusWeakHessian (r t) s H)
    (hg : ∀ j i, LpGrowth (torusVolume d) (H j i) L) (k : Fin (d*d)) :
    LpGrowth (torusVolume d) (canonicalHess r t k) L := by
  obtain ⟨⟨j,i⟩,rfl⟩ := (finProdFinEquiv : (Fin d × Fin d) ≃ Fin (d*d)).surjective k
  exact (hg j i).congr_ae (ae_restrict_of_ae (hw.hessian_ae j i).symm)

/-- The first-order bound and Hessian growth need only hold for some
weak witnesses. The conclusion uses the canonical derivatives of the
input density at every real exponent at least one. -/
theorem TorusWeakHessian.sobolev (hw : TorusWeakHessian (r t) s H)
    (hm : Measurable (Function.uncurry r)) (h : W1Slice (r t) B C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hg : ∀ j i, LpGrowth (torusVolume d) (H j i) L) (hp : 1 ≤ p) :
    TorusSobolevAt (r t) (ENNReal.ofReal p) (max (max B C) (p * (2 * L))) := by
  have hu := hw.canonical
  have htime : Measurable (fun x : Cell d => (t,x)) := measurable_prodMk_left
  refine ⟨CellLpAt.of_bound (hm.comp htime) hu.gradient.periodic
    hB h.bounded _ ((le_max_left _ _).trans (le_max_left _ _)),
    canonicalGrad r t,canonicalHess r t,fun j => ⟨?_,hu.gradient.weak j⟩,?_⟩
  · exact CellLpAt.of_bound ((canonicalGrad_measurable hm j).comp htime)
      (hu.gradient.periodic_grad j) hC (h.canonical_bound j) _
      ((le_max_right _ _).trans (le_max_left _ _))
  intro k
  obtain ⟨⟨j,i⟩,rfl⟩ := (finProdFinEquiv : (Fin d × Fin d) ≃ Fin (d*d)).surjective k
  simp only [Equiv.symm_apply_apply]
  let k := finProdFinEquiv (j,i)
  have hm' := (canonicalHess_measurable hm k).comp htime
  change Measurable (canonicalHess r t k) at hm'
  have ht : ∀ a : Fin d → ℤ, Function.Periodic (canonicalHess r t k) (fun l => (a l : ℝ)) :=
    (hu.rows j).periodic_grad i
  exact ⟨CellLpAt.of_growth hm' ht (hw.canonical_growth hg k) hL hp (le_max_right _ _),
    (hu.rows j).weak i⟩
end JabinWang
