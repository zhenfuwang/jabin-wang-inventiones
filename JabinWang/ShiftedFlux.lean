import JabinWang.ShiftedRate
import JabinWang.ExistenceLocalIdentity

/-!
# Mixed entropy cancellation against bounded potentials
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s : ℝ}

namespace ShiftTrial

variable (D : ShiftTrial N d T)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (L : System d E) {K : ℝ}

theorem cancel {p : ℝ} (hp : 0 < p) (A B c w U σ : ℝ) :
    (p * U - w * σ) * ((A * p⁻¹ + B * c) * w) +
    (-(w * U) + σ * action p w) * A + B * c * (σ * w ^ 2 - p * w * U) = 0 := by
  unfold action
  field_simp
  ring

def excess (k : Axis N d) (z : SpaceTime N d) :=
  L.σ * D.witness.w k z ^ 2 - D.density z * D.witness.w k z * (L.production N T).U k z

theorem flux_cancel (i : Fin N) (a : Fin d) (z : SpaceTime N d) :
    L.flux i a (dx i a D.u.val) D.witness.toState z +
      L.work i a D.witness.toState z * D.A z.1 +
      D.B z.1 * D.M.curvature (D.density z) * D.excess L (i,a) z =
    siteForm (L.multiplier a) i (jointPartial i a (fun x => D.potential (z.1,x))) z.2 -
      ∑ j, dx i j (dx i a D.potential) z * particleRow (L.W a j) i z := by
  have he (j : Fin d) : pairing i j (dx i a D.u.val) D.witness.toState z =
      dx i j (dx i a D.potential) z := (D.hessian i a j z).symm
  have hs : siteFlux (L.multiplier a) i (dx i a D.u.val) D.witness.toState z =
      siteForm (L.multiplier a) i (jointPartial i a (fun x => D.potential (z.1,x))) z.2 := by
    have ht : D.witness.p z * dx i a D.u.val z = dx i a D.potential z :=
      (D.potential_dx i a z).symm
    simp only [siteFlux,siteForm,he,ht]
    rfl
  have hc := cancel (D.positive z) (D.A z.1) (D.B z.1) (D.M.curvature (D.density z))
    (D.witness.w (i,a) z) (particleRow (L.U a) i z) L.σ
  have hd : dx i a D.u.val z = D.multiplier z * D.witness.w (i,a) z := D.dx_identity i a z
  simp only [System.flux,hs,he,System.work,excess,State.I]
  rw [hd,multiplier,show D.witness.p z = D.density z from rfl,
    show (L.production N T).U (i,a) z = particleRow (L.U a) i z from rfl]
  linear_combination hc

end ShiftTrial

end

end Existence

end JabinWang
