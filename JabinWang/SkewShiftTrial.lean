import JabinWang.SkewEvolution
import JabinWang.MomentSingle

/-!
# Skew cancellation for the mixed entropy and moment trials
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

variable {K δ : ℝ}

namespace Potential

variable (A : Potential d) (L : System d E) (P : Initial N d)

/-- In a mixed trial the test gradient is a scalar multiple of the
density gradient. The scalar can depend on space and time. -/
theorem variation_shift (D : ShiftTrial N d T) (z : SpaceTime N d) :
    A.variation D.u.val D.witness.toState z = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have ht := A.transpose (z.2 i) (fun j => dx i j D.density z) (fun j => dx i j D.density z)
  have hz : (∑ j, rotated A D.density i j z * dx i j D.density z) = 0 := by
    unfold rotated
    linarith only [ht]
  calc
    _ = D.multiplier z * ∑ j, rotated A D.density i j z * dx i j D.density z := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change dx i j D.density z * _ = _
      have he : rotated A D.u.val i j z = D.multiplier z * rotated A D.density i j z := by
        simp only [rotated, D.dx_identity, mul_sum, mul_left_comm _ (D.multiplier z)]
      rw [he]
      ring
    _ = 0 := by rw [hz, mul_zero]

theorem shifted_single (W : MomentBatch N d) (hT : 0 ≤ T) (hK : (L.production N T).Envelope K)
    (u : Test N d T) (h : TimeWeight T) :
    let v := (W.trial u h K).witness.toState
    A.residual L P u v + (L.production N T).penalty P.S h v +
      W.gap P (shiftFactor K T L.σ) v ≤ 0 := by
  intro v
  have hz : ∀ z, A.variation u.val v z = 0 := A.variation_shift (W.trial u h K)
  simp only [residual, hz, integral_zero, add_zero]
  exact W.single_test P L hT hK u h

theorem shifted_feasible (W : MomentBatch N d) (hT : 0 ≤ T)
    (hK : (L.production N T).Envelope K) (u : Test N d T) (h : TimeWeight T) :
    ∃ v : Trial (region N d T) (Axis N d),
      (Gradient v.toState ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant v.toState)) ∧
      A.residual L P u v.toState + (L.production N T).penalty P.S h v.toState +
        W.gap P (shiftFactor K T L.σ) v.toState ≤ 0 := by
  by_cases hp : ExchangeableDensity (torusVolume d) P.p
  · let D := W.trial u.average h K
    have hf (e : Perm N) : Fixed D.witness.toState e := W.average_fixed u h K e
    refine ⟨D.witness,⟨D.gradient,fun _ => invariant_of_fixed (fun e => (hf e).1)⟩,?_⟩
    rw [← A.residual_average L P u D.witness.toState (fun e => A.residual_relabel L P (hf e) hp u)]
    exact A.shifted_single L P W hT hK u.average h
  exact ⟨(W.trial u h K).witness,⟨(W.trial u h K).gradient,fun h => (hp h).elim⟩,
    A.shifted_single L P W hT hK u h⟩

theorem conditional_balance (hT : 0 ≤ T) :
    Balance P.S (L.production N T)
      (fun v => Gradient v ∧ (ExchangeableDensity (torusVolume d) P.p → Invariant v))
      (A.residual L P) := by
  by_cases hp : ExchangeableDensity (torusVolume d) P.p
  · simpa only [hp,true_implies] using A.symmetric_balance L P hT hp
  simpa only [hp,false_implies,and_true] using A.balance L P hT

end Potential

end Skew

end

end JabinWang
