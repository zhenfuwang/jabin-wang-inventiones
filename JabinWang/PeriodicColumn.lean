import JabinWang.PeriodicTest
import JabinWang.SobolevEmbedding
import JabinWang.LocalMollification
import JabinWang.DoubleDivergence

/-!
# Testing a double divergence against a Sobolev density

The scalar density and both levels of weak derivatives are convolved
using the same spatial kernel. This yields smooth periodic scalar tests
with Hessians converging in L¹ on the torus. The weak cancellation
therefore holds against the original Hessian.
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ} {f : Cell d → ℝ} {D : InteractionFields (Cell d) d} {M K : ℝ}

/-- The approximations are genuine scalar tests, with their classical
partial derivatives taken in the original order. -/
theorem SpatialSobolev.approximation (h : SpatialSobolev f D M) :
    (∀ n, PeriodicTest (smoothSeq volume f n)) ∧
    ∀ k, LpApproximation (torusVolume d) 1 (fun n => cellHessian (smoothSeq volume f n) k)
      (D.hess k) := by
  refine ⟨fun n => ⟨smoothSeq_smooth h.density.local n,
    fun b => smoothSeq_periodic (h.density.periodic b) n⟩, fun k => ?_⟩
  let j := finProdFinEquiv.symm k
  have he (n : ℕ) : cellHessian (smoothSeq volume f n) k = smoothSeq volume (D.hess k) n := by
    have hj : cellPartial j.1 (smoothSeq volume f n) = smoothSeq volume (D.grad j.1) n :=
      funext ((h.weak.1 j.1).smoothSeq h.density.local n)
    change cellPartial j.2 (cellPartial j.1 _) = _
    rw [hj]
    exact funext ((h.weak.2 k).smoothSeq (h.grad j.1).local n)
  simp_rw [he]
  exact smoothSeq_torus_L1 (h.hess k).local

/-- The column condition is a consequence of the weak double divergence
identity and the Sobolev hypotheses on the time slice. -/
theorem SpatialSobolev.column (h : SpatialSobolev f D M)
    (hm : ∀ k, Measurable (Function.uncurry (D.V k))) (hb : ∀ k x y, |D.V k x y| ≤ K)
    (hdiv : DoubleDivergenceFree (torusVolume d) D.V PeriodicTest cellHessian) (y : Cell d) :
    (∫ x, ∑ k, D.V k x y * D.hess k x ∂torusVolume d) = 0 :=
  hdiv.column hm hb h.approximation.1 h.approximation.2 y

end JabinWang
