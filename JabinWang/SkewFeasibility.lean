import JabinWang.SkewResidual

/-!
# Separation with and without exchangeability for a skew drift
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

namespace Potential

variable (A : Potential d) (L : System d E) (P : Initial N d)

theorem balance (hT : 0 ≤ T) :
    Balance P.S (L.production N T) Gradient (A.residual L P) where
  time := hT
  domain := gradient_domain N d T
  observable := A.residual_observable L P
  add u w := ⟨u.add w, A.residual_add L P u w⟩
  mul u c := ⟨u.scale c, A.residual_scale L P u c⟩
  mass := A.residual_mass L P T
  single u h := ⟨u.witness h, u.witness_gradient h, A.single L P u h hT⟩

theorem residual_average (u : Test N d T) (v : Population N d T)
    (h : ∀ e, A.residual L P (u.relabel e) v = A.residual L P u v) :
    A.residual L P u.average v = A.residual L P u v := by
  classical
  have ht (s : Finset (Perm N)) :
      A.residual L P (u.total s) v = ∑ e ∈ s, A.residual L P (u.relabel e) v := by
    induction s using Finset.induction_on with
    | empty =>
      have he : u.total ∅ = u.scale 0 := Test.ext fun z => by simp [Test.total, Test.scale]
      rw [he, A.residual_scale, zero_mul, sum_empty]
    | @insert e s he ih =>
      have hx : u.total (insert e s) = (u.relabel e).add (u.total s) := by
        apply Test.ext
        intro z
        simp only [Test.total, Test.add, sum_insert he]
      rw [hx, A.residual_add, ih, sum_insert he]
  have hn : (Fintype.card (Perm N) : ℝ) ≠ 0 := by positivity
  simp only [Test.average, A.residual_scale, ht, h, Finset.sum_const,
    card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- In the invariant problem take the exponential of the averaged test.
This retains pointwise skew cancellation for that test. -/
theorem symmetric_balance (hT : 0 ≤ T) (hp : ExchangeableDensity (torusVolume d) P.p) :
    Balance P.S (L.production N T) (fun v => Gradient v ∧ Invariant v) (A.residual L P) := by
  have h := A.balance L P hT
  refine ⟨hT, domain_inter h.domain (invariant_domain N d T), h.observable, h.add,
    h.mul, h.mass, ?_⟩
  intro u w
  let v := u.average.witness w
  have hf (e : Perm N) : Fixed v.toState e := u.average_witness_fixed w e
  refine ⟨v, ⟨u.average.witness_gradient w, invariant_of_fixed (fun e => (hf e).1)⟩, ?_⟩
  rw [← A.residual_average L P u v.toState (fun e => A.residual_relabel L P (hf e) hp u)]
  exact A.single L P u.average w hT

end Potential

end Skew

end

end JabinWang
