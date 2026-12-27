import JabinWang.ExistenceRelabel
import JabinWang.ExistenceResidual
import JabinWang.CyclicMarginal

/-!
# Permutation invariance of the weak equation
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Fixed (v : Population N d T) (e : Perm N) : Prop :=
  (∀ z, v.p (shuffle d e z) = v.p z) ∧
  ∀ i j z, v.w (e i,j) z = v.w (i,j) (shuffle d e z)

theorem row_shuffle (k : Cell d → ℝ) (e : Perm N) (i : Fin N) (z : SpaceTime N d) :
    particleRow k (e i) z = particleRow k i (shuffle d e z) := by
  unfold particleRow empiricalRowMean
  exact congrArg (· / (N : ℝ)) (Equiv.sum_comp e
    (fun l => k (z.2 (e i) - z.2 l))).symm

namespace System
variable (L : System d E)
  {v : Population N d T} {e : Perm N}

theorem flux_relabel (hf : Fixed v e) (i : Fin N) (a : Fin d) {b : SpaceTime N d → ℝ}
    (hb : MovingConfiguration b) (z : SpaceTime N d) :
    L.flux (e i) a (fun z => b (shuffle d e z)) v z =
      L.flux i a b v (shuffle d e z) := by
  have he : L.outside (e i) a z = L.outside i a (shuffle d e z) := rfl
  simp only [flux, he, pairing, dx_shuffle hb e, hf.1, hf.2, row_shuffle]

theorem generator_relabel (hf : Fixed v e) (u : Test N d T) (z : SpaceTime N d) :
    L.generator (u.relabel e).val v z = L.generator u.val v (shuffle d e z) := by
  unfold generator
  rw [← Equiv.sum_comp e (fun i => ∑ a, L.flux i a (dx i a (u.relabel e).val) v z)]
  simp only [Test.relabel, dt_shuffle, dx_shuffle u.moving e, hf.1,
    L.flux_relabel hf _ _ (dx_moving u.moving _ _)]

theorem residual_relabel (hf : Fixed v e) (P : Initial N d)
    (hp : ExchangeableDensity (torusVolume d) P.p) (u : Test N d T) :
    L.residual P (u.relabel e) v = L.residual P u v := by
  unfold residual
  have hi := (measurePreserving_piCongrLeft (fun _ : Fin N => torusVolume d) e).symm
  apply congrArg₂ (· + ·)
  · refine Eq.trans (integral_congr_ae ?_) (hi.integral_comp' (fun x => P.p x * u.val (0,x)))
    filter_upwards [hp e] with x hx
    exact congrArg (· * u.val (0,x ∘ e)) hx.symm
  simp only [L.generator_relabel hf]
  exact (shuffle_preserves d T e).integral_comp' (L.generator u.val v)

end System

end JabinWang.Existence
