import JabinWang.MorreyCone
import JabinWang.PeriodicParts

/-!
# A periodic Sobolev function with many superposed peaks
-/

namespace JabinWang
open MeasureTheory Set Filter Finset Morrey Inviscid
open scoped ENNReal NNReal Topology

namespace Morrey

noncomputable section

variable {m n : ℕ} {q A B C : ℝ} {x : Cell 2}

def coneSum (n : ℕ) (x : Cell 2) : ℝ := ∑ i ∈ range n, cone i x

def coneGradient (n : ℕ) (j : Fin 2) (x : Cell 2) : ℝ :=
  ∑ i ∈ range n, cellPartial j (cone i) x

theorem coneSum_continuous (n) : Continuous (coneSum n) :=
  continuous_finset_sum _ fun i _ => (cone_lipschitz i).continuous

theorem coneSum_center (n) : coneSum n 0 = n := by simp [coneSum,cone_center]

theorem coneSum_opposite (n) : coneSum n opposite = 0 := by simp [coneSum,cone_opposite]

theorem coneSum_w11 (n) : TorusW11 (coneSum n) (coneGradient n) := by
  have h (i) := (cone_periodic i).w11
  refine ⟨fun b x => sum_congr rfl (fun i _ => (h i).periodic b x),
    integrable_finset_sum _ (fun i _ => (h i).integrable),
    fun j b x => sum_congr rfl (fun i _ => (h i).periodic_grad j b x),
    fun j => integrable_finset_sum _ (fun i _ => (h i).integrable_grad j),?_⟩
  intro j φ hφ
  simp only [coneGradient,coneSum,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => hφ.integrable_mul_right ((h i).integrable_grad j)),
    integral_finset_sum _ (fun i _ => (hφ.partial j).integrable_mul_right (h i).integrable),
    ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => (h i).weak j φ hφ

def coneSlope (n : ℕ) := weakGradientSize (coneGradient n)

theorem coneSlope_nonneg (n x) : 0 ≤ coneSlope n x := by
  unfold coneSlope weakGradientSize
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem coneSlope_measurable (n) : Measurable (coneSlope n) := by
  unfold coneSlope weakGradientSize coneGradient cellPartial
  exact Finset.measurable_sum univ fun j _ => (Finset.measurable_sum (range n) fun i _ =>
    measurable_fderiv_apply_const ℝ (cone i) (Pi.single j 1)).abs

theorem coneSlope_step (n x) : coneSlope (n+1) x ≤ coneSlope n x + 2 * scale n := by
  have he : coneSlope (n+1) x ≤ ∑ j : Fin 2, (|coneGradient n j x| + scale n) := by
    unfold coneSlope weakGradientSize
    refine sum_le_sum fun j _ => ?_
    rw [coneGradient,sum_range_succ]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (lipschitz_partial_bound (cone_lipschitz n) j x))
  simpa [coneSlope,weakGradientSize,sum_add_distrib] using he

theorem coneSlope_bound (n x) : coneSlope n x ≤ 2 * scale n := by
  induction n with
  | zero => simp [coneSlope,weakGradientSize,coneGradient,scale]
  | succ n ih =>
    rw [scale_succ]
    linarith only [ih,coneSlope_step n x]

theorem coneSlope_stable (hx : 1 / scale n < ‖torusPoint x‖) :
    coneSlope (n+1) x = coneSlope n x := by
  simp only [coneSlope,weakGradientSize,coneGradient,sum_range_succ,
    fun j => cone_partial_zero j hx,add_zero]

end
end Morrey
end JabinWang
