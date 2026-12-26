import JabinWang.MeasurablePartials
import JabinWang.SobolevData
import JabinWang.KernelFields

/-!
# Canonical spatial derivatives of the reference density

Spatial mollification selects the gradient and then the Hessian directly
from the density. On every Sobolev slice these versions agree almost
everywhere with the original weak derivatives and have the same cell
norms. Joint measurability follows from that of the density alone.
-/

namespace JabinWang
open MeasureTheory Filter

variable {d : ℕ} {r : ℝ → Cell d → ℝ} {s M : ℝ} {D : InteractionFields (Cell d) d}

/-- The gradient selected by differentiating the spatial mollifications. -/
noncomputable def canonicalGrad (r : ℝ → Cell d → ℝ) (s : ℝ) (j : Fin d) : Cell d → ℝ :=
  partialVersion r (Pi.single j 1) s

/-- Differentiate the selected gradient in the second coordinate of the
ordered Hessian index. -/
noncomputable def canonicalHess (r : ℝ → Cell d → ℝ) (s : ℝ) (k : Fin (d * d)) : Cell d → ℝ :=
  let j := finProdFinEquiv.symm k
  partialVersion (fun q => canonicalGrad r q j.1) (Pi.single j.2 1) s

theorem canonicalGrad_measurable (hm : Measurable (Function.uncurry r)) (j : Fin d) :
    Measurable (fun z : ℝ × Cell d => canonicalGrad r z.1 j z.2) :=
  partialVersion_measurable hm (Pi.single j 1)

theorem canonicalHess_measurable (hm : Measurable (Function.uncurry r)) (k : Fin (d * d)) :
    Measurable (fun z : ℝ × Cell d => canonicalHess r z.1 k z.2) := by
  let j := finProdFinEquiv.symm k
  exact partialVersion_measurable (F := fun q => canonicalGrad r q j.1)
    (canonicalGrad_measurable hm j.1) (Pi.single j.2 1)

/-- On one Sobolev slice the selected derivative is a limsup of smooth
functions. Its cell norm agrees with that of the weak derivative. -/
private theorem partialVersion_cellLp {g : Cell d → ℝ} {v : Cell d}
    (h : WeakPartial volume (r s) g v) (hr : CellLp (r s) M) (hg : CellLp g M) :
    CellLp (partialVersion r v s) M := by
  have havg (n : ℕ) (x : Cell d) : partialAverage r v n s x = smoothSeq volume g n x :=
    (fderiv_mollify _ hr.local x v).symm.trans (h.smoothSeq hr.local n x)
  have hslice : Measurable (partialVersion r v s) := by
    unfold partialVersion
    simp_rw [havg]
    exact Measurable.limsup (fun n => (smoothSeq_smooth hg.local n).continuous.measurable)
  have he : partialVersion r v s =ᵐ[torusVolume d] g :=
    ae_restrict_of_ae (h.partialVersion_eq hr.local hg.local)
  refine ⟨hslice, fun b => h.partialVersion_periodic hr.local (hg.periodic b),
    (memLp_congr_ae he).mpr hg.mem, ?_⟩
  rw [eLpNorm_congr_ae he]
  exact hg.bound

namespace SpatialSobolev

theorem canonicalGrad_eq (h : SpatialSobolev (r s) D M) (j : Fin d) :
    canonicalGrad r s j =ᵐ[volume] D.grad j :=
  (h.weak.1 j).partialVersion_eq h.density.local (h.grad j).local

theorem canonicalGrad_cellLp (h : SpatialSobolev (r s) D M) (j : Fin d) :
    CellLp (canonicalGrad r s j) M :=
  partialVersion_cellLp (h.weak.1 j) h.density (h.grad j)

private theorem canonicalGrad_weak (h : SpatialSobolev (r s) D M) (k : Fin (d * d)) :
    let j := finProdFinEquiv.symm k
    WeakPartial volume (canonicalGrad r s j.1) (D.hess k) (Pi.single j.2 1) :=
  (h.weak.2 k).congr (h.canonicalGrad_eq _) (ae_eq_refl _)

theorem canonicalHess_eq (h : SpatialSobolev (r s) D M) (k : Fin (d * d)) :
    canonicalHess r s k =ᵐ[volume] D.hess k := by
  let j := finProdFinEquiv.symm k
  exact (h.canonicalGrad_weak k).partialVersion_eq (F := fun q => canonicalGrad r q j.1)
    (s := s) (h.canonicalGrad_cellLp j.1).local (h.hess k).local

theorem canonicalHess_cellLp (h : SpatialSobolev (r s) D M) (k : Fin (d * d)) :
    CellLp (canonicalHess r s k) M := by
  let j := finProdFinEquiv.symm k
  exact partialVersion_cellLp (r := fun q => canonicalGrad r q j.1) (s := s)
    (h.canonicalGrad_weak k) (h.canonicalGrad_cellLp j.1) (h.hess k)

/-- Replacing both derivatives by the selected versions preserves the
Sobolev data for any choice of the two interaction potentials. -/
theorem canonical (h : SpatialSobolev (r s) D M)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ) :
    SpatialSobolev (r s) (kernelFields W U (canonicalGrad r) (canonicalHess r) s) M :=
  ⟨h.density, h.canonicalGrad_cellLp, h.canonicalHess_cellLp,
    fun j => (h.weak.1 j).congr (ae_eq_refl _) (h.canonicalGrad_eq j),
    fun k => (h.weak.2 k).congr (h.canonicalGrad_eq _) (h.canonicalHess_eq k)⟩

end SpatialSobolev
end JabinWang
