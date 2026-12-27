import JabinWang.ExistenceRelabel
import JabinWang.ExistenceResidual

/-!
# Symmetrization of a terminal test by averaging over labels
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

namespace Test

theorem ext {u w : Test N d T} (h : ∀ z, u.val z = w.val z) : u = w := by
  cases u
  cases w
  congr
  exact funext h

noncomputable def total (u : Test N d T) (s : Finset (Perm N)) : Test N d T where
  val z := ∑ e ∈ s, (u.relabel e).val z
  moving := ⟨ContDiff.sum (s := s) (f := fun e => (u.relabel e).val)
      (fun e _ => (u.relabel e).moving.smooth),
    fun t a x => Finset.sum_congr rfl fun e _ => (u.relabel e).moving.periodic t a x⟩
  terminal x := Finset.sum_eq_zero fun e _ => (u.relabel e).terminal x

noncomputable def average (u : Test N d T) :=
  (u.total Finset.univ).scale (Fintype.card (Perm N) : ℝ)⁻¹

theorem average_fixed (u : Test N d T) (e : Perm N) (z : SpaceTime N d) :
    u.average.val (shuffle d e z) = u.average.val z := by
  simp only [average, scale, total, relabel, shuffle_comp]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulLeft e)
    (fun f : Perm N => u.val (shuffle d f z)))

end Test

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (L : System d E) (P : Initial N d) (u : Test N d T) (v : Population N d T)

theorem System.residual_total (s : Finset (Perm N)) :
    L.residual P (u.total s) v = ∑ e ∈ s, L.residual P (u.relabel e) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : u.total ∅ = u.scale 0 := Test.ext fun z => by simp [Test.total, Test.scale]
    rw [he, L.residual_scale, zero_mul, Finset.sum_empty]
  | @insert e s he ih =>
    have ht : u.total (insert e s) = (u.relabel e).add (u.total s) := by
      apply Test.ext
      intro z
      simp only [Test.total, Test.add, Finset.sum_insert he]
    rw [ht, L.residual_add, ih, Finset.sum_insert he]

theorem System.residual_average
    (h : ∀ e, L.residual P (u.relabel e) v = L.residual P u v) :
    L.residual P u.average v = L.residual P u v := by
  have hn : (Fintype.card (Perm N) : ℝ) ≠ 0 := by positivity
  simp only [Test.average, L.residual_scale, L.residual_total, h, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

end JabinWang.Existence
