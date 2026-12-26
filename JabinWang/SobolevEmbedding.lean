import JabinWang.SobolevData
import JabinWang.SobolevAverage
import JabinWang.DyadicGradient

/-!
# The periodic spatial embedding at exponent d + 1

Apply the dyadic estimate to each weak first derivative. Its derivatives
are the corresponding row of the Hessian, with the same cell norm bound.
This gives a spatial Lipschitz representative with a uniform constant.
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ} {M : ℝ} {f : Cell d → ℝ} {D : InteractionFields (Cell d) d}

/-- A uniform bound for each component of the gradient. -/
noncomputable def sobolevGradientBound (d : ℕ) (M : ℝ) : ℝ :=
  dyadicConstant d (sobolevAverageConstant d M)

theorem sobolevGradientBound_nonneg (d : ℕ) (M : ℝ) : 0 ≤ sobolevGradientBound d M :=
  dyadicConstant_nonneg _ _

theorem CellLp.local (h : CellLp f M) : LocallyIntegrable f volume :=
  periodic_locallyIntegrable h.periodic h.first.1

theorem CellLp.dyadic (h : CellLp f M) (n : ℕ) (x : Cell d) :
    ‖smoothSeq volume f (2 ^ ((d + 1) * n) - 1) x‖ ≤
      sobolevAverageConstant d M * (2 : ℝ) ^ (d * n) :=
  smoothSeq_dyadic_bound (ENNReal.toReal_nonneg.trans h.bound)
    h.measurable h.periodic h.power.1 h.power.2 n x

/-- The same estimate holds for the density or any first derivative. -/
theorem CellLp.essential_bound (h : CellLp f M) {g : Fin d → Cell d → ℝ}
    (hg : ∀ j, CellLp (g j) M) (hw : ∀ j, WeakPartial volume f (g j) (Pi.single j 1)) :
    ∀ᵐ x ∂volume, ‖f x‖ ≤ sobolevGradientBound d M := by
  apply ae_bound_of_dyadic (sobolevAverageConstant_nonneg d M) h.local hw
  · intro x
    simpa using h.dyadic 0 x
  · exact fun j => (hg j).dyadic

theorem SpatialSobolev.gradient (h : SpatialSobolev f D M) (j : Fin d) :
    ∀ᵐ x ∂volume, ‖D.grad j x‖ ≤ sobolevGradientBound d M := by
  refine (h.grad j).essential_bound
    (g := fun i => D.hess (finProdFinEquiv (j, i))) (fun _ => h.hess _) ?_
  intro i
  simpa using h.weak.2 (finProdFinEquiv (j, i))

theorem SpatialSobolev.lipschitz (h : SpatialSobolev f D M) :
    ∃ r : Cell d → ℝ, r =ᵐ[volume] f ∧
      ∀ x y, dist (r x) (r y) ≤ d * sobolevGradientBound d M * dist x y :=
  exists_lipschitz_of_weak_bound (sobolevGradientBound_nonneg d M)
    h.density.local h.weak.1 h.gradient

end JabinWang
