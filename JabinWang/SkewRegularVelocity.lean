import JabinWang.SkewMollification
import JabinWang.SkewRepresentation
import JabinWang.PeriodicSmoothModel

/-!
# The ordinary velocity of a regularized potential
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

variable {U : Ultrafilter ℕ} {q : ℕ → Population N d T} {B : ℕ → Potential d}

namespace Potential

open PeriodicFlow

variable (A : Potential d)

def rows (n : ℕ) (j : Fin d) := classicalDivergence ((A.mollified n).coeff j)

theorem rows_test (n : ℕ) (j : Fin d) : PeriodicTest (A.rows n j) :=
  classicalDivergence_test fun k => A.smooth_entry j k n

/-- The row divergence is now an ordinary smooth velocity. Bounds on
this velocity may depend on the smoothing scale. -/
def velocity (e : Fin d → E) (n : ℕ) := smoothField e (A.rows n)

theorem velocity_bounded {e : Fin d → E} (he : Orthonormal ℝ e) (n : ℕ) :
    MemLp (A.velocity e n) ⊤ (torusVolume d) :=
  smooth_field_bounded he (A.rows_test n)

theorem velocity_represents {e : Fin d → E} (he : Orthonormal ℝ e) (n : ℕ) :
    Represents (A.mollified n) (A.velocity e n) e := by
  have h := smooth_field_divergence he (A.rows_test n)
  refine ⟨h.measurable,h.periodic,(A.velocity_bounded he n).integrable le_top,?_⟩
  intro j u hu
  have hc (x) : ⟪A.velocity e n x, e j⟫ = A.rows n j x :=
    congrFun (smooth_component he (A.rows n) j) x
  simp only [hc]
  exact ((integrableKernel_of_smooth fun k => A.smooth_entry j k n).divergence.action u hu).symm

theorem velocity_absolute (e : OrthonormalBasis (Fin d) ℝ E) (n : ℕ) :
    AbsolutePotential (fun x => ‖A.velocity e n x‖) :=
  (fieldMultiplier_iff e (A.velocity_represents e.orthonormal n).divergence).mp
    (FieldMultiplier.of_top e (A.velocity_bounded e.orthonormal n))

end Potential

end Skew

end

end JabinWang
