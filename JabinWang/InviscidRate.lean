import JabinWang.InviscidBalance
import JabinWang.InviscidDual

/-!
# The tested rate and its logarithmic limit

The scalar input is the heat operator applied to the test.
For the logarithm of a reference solution it has a first-order
expression. The mean-field row cancels the corresponding part
of the empirical sum with no change to the diagonal convention.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real Set Finset FirstOrder
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def heatOperator (σ : ℝ) (φ : ℝ × Cell d → ℝ) (z : ℝ × Cell d) : ℝ :=
  timeDerivative φ z - σ * testLap φ z

noncomputable def rowMean (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ)
    (r : ℝ → Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) (z : ℝ × Cell d) : ℝ :=
  ∫ y, pairField K D (g z.1) z.2 y ∂law (r z.1)

noncomputable def logSource (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ)
    (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (σ : ℝ) (r : ℝ → Cell d → ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) (z : ℝ × Cell d) : ℝ :=
  σ * testPower e g z - ⟪F z.2, gradientVector e g z⟫ - f z.2 - rowMean K D r g z

noncomputable def evaluatedRate (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ)
    (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (σ τ : ℝ)
    (b : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (z : ℝ × (Fin N → Cell d)) : ℝ :=
  movingSum N (fun y => b y + ⟪F y.2, gradientVector e g y⟫ + f y.2 -
    τ * tilt σ τ ^ 2 * testPower e g y) z + meanInteraction (pairField K D (g z.1)) z.2

variable (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ)
  (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (σ τ : ℝ)
  (r : ℝ → Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)

theorem meanInteraction_div (u : Fin d → Cell d → ℝ) (x : Fin N → Cell d) :
    meanInteraction (pairField K D u) x =
      meanInteraction (pairField K 0 u) x + meanInteraction (fun x y => D (x - y)) x := by
  simp only [meanInteraction, pairSum, pairField, Pi.zero_apply, add_zero, sum_add_distrib,
    add_div]

theorem dualTest_eq (φ : ℝ × Cell d → ℝ) (z : ℝ × (Fin N → Cell d)) :
    dualTest e F f K D σ τ φ z =
      evaluatedRate e F f K D σ τ (heatOperator σ φ) (testGradient φ) z := by
  rw [evaluatedRate, meanInteraction_div, dualTest, generator, totalDiv, pairDiv]
  simp only [movingSum, transport, heatOperator, liftSum, sum_add_distrib, sum_sub_distrib,
    ← mul_sum]
  ring

theorem interaction_eq (z : ℝ × (Fin N → Cell d)) :
    interaction K D r g z =
      meanInteraction (pairField K D (g z.1)) z.2 - movingSum N (rowMean K D r g) z := by
  have he (V : Cell d → Cell d → ℝ) :
      meanInteraction V z.2 = ∑ i, empiricalRowMean V i z.2 := by
    simp only [meanInteraction, pairSum, empiricalRowMean, sum_div]
  simp only [interaction, he, fluctuation, empiricalRowMean_centered, sum_sub_distrib,
    movingSum, rowMean]

theorem evaluatedRate_log (hz : τ = 0 → σ = 0) (z : ℝ × (Fin N → Cell d)) :
    evaluatedRate e F f K D σ τ (logSource e F f K D σ r g) g z =
      interaction K D r g z - mismatch σ τ * movingSum N (testPower e g) z := by
  rw [evaluatedRate, interaction_eq, ← (tilt_eq hz).2]
  simp only [movingSum, logSource, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring

end JabinWang.Inviscid
