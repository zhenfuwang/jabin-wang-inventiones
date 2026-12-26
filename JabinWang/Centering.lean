import JabinWang.RowLimit
import JabinWang.WeightedTests

/-!
# Centering the weak drift in equation (6)

Adding the mean velocity and subtracting the mean interaction preserves
the drift. The vector terms cancel directly. For the matrix terms a
weighted coordinate test transfers the derivative from the reference
density to the product of the particle density and the test gradient.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsFiniteMeasure μ]
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {F : Cell d → E} {e : Fin d → E}
  {r : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d} {K M : ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {R : ReferenceEquation (Cell d) E}
  {T : TestData (Fin N → Cell d) E N}

/-- The identity holds for a time integral or a single time slice,
provided that the weighted coordinate product rule holds on that law. -/
theorem RowReference.centering (h : RowReference μ r P M) (hk : KernelSplit κ W U K)
    (hW : ∀ s, (P s).V = translatedMatrix W)
    (hU : ∀ s, (P s).U = fun j x y => U j (x - y))
    (hR : ∀ s x, R.drift s x = F x + meanVelocity W U r P e s x)
    (hF : ∀ i : Fin N, Integrable (fun z => F (z.2 i)) μ)
    (ha : RowApproximation μ r P)
    (hv : ∀ i, MemLp (T.grad i) ∞ μ)
    (hH : ∀ i k, Integrable (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k) μ)
    (hw : ∀ i k, WeightedCoordinate μ i (finProdFinEquiv.symm k).2
      (fun z => ⟪T.grad i z, e (finProdFinEquiv.symm k).1⟫)
      (weightedTestDerivative e u T.grad ((torusTests N e).hessian T) i k)) :
    liouvilleDrift μ (torusVolume d) r P e u R (torusTests N e) T =
      uncenteredDrift μ F W U e u T := by
  let H := weightedTestDerivative e u T.grad ((torusTests N e).hessian T)
  let w := fun k : Fin (d * d) => W (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have he (i : Fin N) (k : Fin (d * d)) :
      (∫ z, ⟪T.grad i z, e (finProdFinEquiv.symm k).1⟫ *
        particleConv (w k) (fun q => (P q).grad (finProdFinEquiv.symm k).2) i z ∂μ) =
      -(∫ z, H i k z * particleConv (w k) r i z ∂μ) := by
    let j := finProdFinEquiv.symm k
    exact (hw i k).convolution (((hv i).inner_const (𝕜 := ℝ) (e j.1)).integrable le_top)
      (hH i k) (hk.matrix_meas j.1 j.2) ⟨K, hk.matrix_bound j.1 j.2⟩
      h.density (h.grad j.2) (ha j.2 i)
  unfold liouvilleDrift uncenteredDrift scoreCross matrixAction
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [ReferenceEquation.lift, hR, h.velocity hk i (hv i) (hF i) e,
    h.vector hk hU i (hv i) e, fun k => h.matrix hk hW i k (hH i k)]
  have he' := sum_congr (s₁ := univ) rfl (fun k _ => he i k)
  simp only [w, H, sum_neg_distrib] at he'
  rw [he', sum_sub_distrib]
  ring

end JabinWang
