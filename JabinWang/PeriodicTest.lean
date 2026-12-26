import JabinWang.TorusMeasure

/-!
# Smooth spatial tests on the periodic cover

Use the same coordinate ordering for the classical Hessian of a test
and the weak second derivatives in the reference equation.
-/

namespace JabinWang
open scoped ContDiff

variable {d : ℕ}

/-- Smooth scalar tests invariant under the integer lattice. -/
def PeriodicTest (φ : Cell d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ b : Fin d → ℤ, Function.Periodic φ (fun j => (b j : ℝ))

/-- Derivative along the j-th coordinate basis vector. -/
noncomputable def cellPartial (j : Fin d) (φ : Cell d → ℝ) (x : Cell d) : ℝ :=
  fderiv ℝ φ x (Pi.single j 1)

/-- The two coordinate indices are encoded in a single finite index. -/
noncomputable def cellHessian (φ : Cell d → ℝ) (k : Fin (d * d)) : Cell d → ℝ :=
  let j := finProdFinEquiv.symm k
  cellPartial j.2 (cellPartial j.1 φ)

end JabinWang
