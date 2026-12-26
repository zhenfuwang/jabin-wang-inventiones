import JabinWang.CellShift

/-!
# Convolution against a periodic reference density

Reflecting the cell exchanges the two factors in a convolution. This lets
us test a bounded periodic kernel against a translated reference density.
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ}

/-- Move the translation from the kernel to the reference density. -/
theorem integral_reference_sub {U r : Cell d → ℝ}
    (hu : ∀ b : Fin d → ℤ, Function.Periodic U (fun j => (b j : ℝ)))
    (hr : ∀ b : Fin d → ℤ, Function.Periodic r (fun j => (b j : ℝ)))
    (hp : ∀ x, 0 ≤ r x) (hm : Measurable r) (a : Cell d) :
    (∫ y, U (a - y) ∂(torusVolume d).withDensity (fun y => ENNReal.ofReal (r y))) =
      ∫ y, U y * r (a - y) ∂torusVolume d := by
  let g := fun x => U x * r (a - x)
  have hper (b : Fin d → ℤ) : Function.Periodic g (fun i => (b i : ℝ)) := by
    intro x
    unfold g
    rw [hu b x, sub_add_eq_sub_sub, (hr b).sub_eq]
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ (integral_cell_sub hper a)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [g, sub_sub_cancel, ENNReal.toReal_ofReal (hp y), smul_eq_mul, mul_comm]

end JabinWang
