import JabinWang.MomentTorusSlice

/-!
# Recovering weak derivatives from the Sobolev data on a single slice
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

theorem TorusSobolev.weak_hessian (h : TorusSobolev (r t) M) :
    TorusWeakHessian (r t) (canonicalGrad r t) (hessianRows r t) := by
  obtain ⟨hu,s,H,hs,hh⟩ := h
  let R := fun (j i : Fin d) => H (finProdFinEquiv (j,i))
  have he (j i) : CellLp (R j i) M ∧ TorusPartial (s j) (R j i) i := by
    simpa only [R,Equiv.symm_apply_apply] using hh (finProdFinEquiv (j,i))
  have hw : TorusWeakHessian (r t) s R :=
    ⟨⟨hu.periodic,hu.first.1,fun j => (hs j).1.periodic,fun j => (hs j).1.first.1,
      fun j => (hs j).2⟩,
      fun j => ⟨(hs j).1.periodic,(hs j).1.first.1,fun i => (he j i).1.periodic,
        fun i => (he j i).1.first.1,fun i => (he j i).2⟩⟩
  exact hw.canonical

theorem Inviscid.W1Slice.cover_range (h : W1Slice u B C)
    (hl : ∀ᵐ x ∂torusVolume d, c ≤ u x) :
    ∀ᵐ x ∂volume, u x ∈ Icc c B := by
  have he := periodic_ae_of_cell (p := fun a => c ≤ a) h.periodic hl
  filter_upwards [he,h.cover] with x hx hy
  exact ⟨hx,(le_abs_self _).trans hy⟩

theorem Inviscid.W1Slice.canonical_cover (h : W1Slice (r t) B C) (j) :
    ∀ᵐ x ∂volume, |canonicalGrad r t j x| ≤ C :=
  periodic_ae_bound (h.gradient.choose_spec.1.canonical.periodic_grad j) (h.canonical_bound j)
end JabinWang
