import JabinWang.InteractionTime
import JabinWang.WeakTesting
import JabinWang.LogProduct

/-!
# Integration by parts for the singular matrix term

Write the force as a distributional divergence of the centered empirical
matrix. Its action on a density times a logarithmic gradient involves
the derivative of that product. The two pieces are the score fluctuation
in (32) and the Hessian contraction in (35).
-/

namespace JabinWang
open MeasureTheory Finset InteractionFields
open scoped RealInnerProductSpace ENNReal

/-- A directional product and quotient rule for the differentiated test
`q * a / r`. Here `q` is the particle density, `a` a reference derivative,
and `u,v` the two directional scores. No division by `q` is needed. -/
theorem hasDerivAt_weighted_log_gradient {q a r : ℝ → ℝ} {x u v H : ℝ}
    (hq : HasDerivAt q (q x * u) x) (ha : HasDerivAt a H x)
    (hr : HasDerivAt r (r x * v) x) (hpos : 0 < r x) :
    HasDerivAt (fun y => q y * (a y / r y))
      (q x * (u * (a x / r x) + (H / r x - v * (a x / r x)))) x := by
  convert hq.mul (ha.div hr hpos.ne') using 1
  simp only [Pi.div_apply]
  field_simp

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {ν : Measure X} {r : ℝ → X → ℝ} {P : ℝ → InteractionFields X d}
  {e : Fin d → E} {u : Fin N → ℝ × (Fin N → X) → E}

/-- The coefficient of the density in the derivative of the weighted
logarithmic gradient. `k` stands for the pair of matrix indices. -/
noncomputable def weightedLogDerivative (r : ℝ → X → ℝ) (P : ℝ → InteractionFields X d)
    (e : Fin d → E) (u : Fin N → ℝ × (Fin N → X) → E)
    (i : Fin N) (k : Fin (d * d)) (z : ℝ × (Fin N → X)) : ℝ :=
  let j := finProdFinEquiv.symm k
  let b := (P z.1).grad j.1 (z.2 i) / r z.1 (z.2 i)
  ⟪u i z, e j.2⟫ * b + ((P z.1).hess k (z.2 i) / r z.1 (z.2 i) -
    ⟪referenceScore e r P i z, e j.2⟫ * b)

/-- A tensor contraction indexed first by particle and then by matrix entry. -/
theorem curvatureTerm_eq (ν : Measure X) (r : ℝ → X → ℝ)
    (P : ℝ → InteractionFields X d) (z : ℝ × (Fin N → X)) :
    curvatureTerm ν r P z = ∑ i, ∑ k, matrixFluctuation ν r P i k z *
      ((P z.1).hess k (z.2 i) / r z.1 (z.2 i)) := by
  simp only [curvatureTerm, meanInteraction, pairSum, tensorKernel,
    matrixFluctuation, empiricalRowMean, rowFluctuation, integral_zero, sub_zero]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_mul, div_mul_eq_mul_div]

/-- Decomposition of the differentiated test into the two terms of Lemma 3. -/
theorem matrix_contraction (ν : Measure X) (r : ℝ → X → ℝ) (P : ℝ → InteractionFields X d)
    (e : Fin d → E) (u : Fin N → ℝ × (Fin N → X) → E) (z : ℝ × (Fin N → X)) :
    (∑ i, ∑ k, matrixFluctuation ν r P i k z * weightedLogDerivative r P e u i k z) =
      (∑ i, matrixScoreTerm ν r P e (u - referenceScore e r P) i z) + curvatureTerm ν r P z := by
  rw [curvatureTerm_eq, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [matrixScoreTerm, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [weightedLogDerivative, Pi.sub_apply, matrixDirections, inner_sub_left,
    real_inner_smul_right]
  ring

/-- Pair the bounded matrix with the weak derivative of the weighted test. -/
noncomputable def matrixAction (μ : Measure (ℝ × (Fin N → X))) (ν : Measure X)
    (r : ℝ → X → ℝ) (P : ℝ → InteractionFields X d)
    (H : Fin N → Fin (d * d) → ℝ × (Fin N → X) → ℝ) : ℝ :=
  ∑ i, ∑ k, ∫ z, matrixFluctuation ν r P i k z * H i k z ∂μ

variable {μ : Measure (ℝ × (Fin N → X))}

/-- The Hessian contraction is integrable as a consequence of the product
rule and integrability of the two score factors. -/
theorem matrixAction_eq
    (hV : ∀ (i : Fin N) k, MemLp (matrixFluctuation ν r P i k) ∞ μ)
    (hH : ∀ i k, Integrable (weightedLogDerivative r P e u i k) μ)
    (ha : ∀ i, Integrable (matrixScoreTerm ν r P e (u - referenceScore e r P) i) μ) :
    matrixAction μ ν r P (weightedLogDerivative r P e u) =
      (∑ i, ∫ z, matrixScoreTerm ν r P e (u - referenceScore e r P) i z ∂μ) +
        (∫ z, curvatureTerm ν r P z ∂μ) ∧ Integrable (curvatureTerm ν r P) μ := by
  let F := fun i k z => matrixFluctuation ν r P i k z * weightedLogDerivative r P e u i k z
  have hi (i : Fin N) k : Integrable (F i k) μ := (hH i k).mul_of_top_right (hV i k)
  have hj (i : Fin N) : Integrable (fun z => ∑ k, F i k z) μ :=
    integrable_finset_sum univ fun k _ => hi i k
  have h₁ := integrable_finset_sum univ fun i _ => hj i
  have h₂ := integrable_finset_sum univ fun i _ => ha i
  have hc : Integrable (curvatureTerm ν r P) μ := by
    refine (h₁.sub h₂).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply, F, matrix_contraction, add_sub_cancel_left]
  refine ⟨?_, hc⟩
  rw [← integral_finset_sum univ (fun i _ => ha i), ← integral_add h₂ hc]
  simp_rw [← matrix_contraction]
  change _ = ∫ z, ∑ i, ∑ k, F i k z ∂μ
  rw [integral_finset_sum univ (fun i _ => hj i)]
  exact sum_congr rfl fun i _ => (integral_finset_sum univ fun k _ => hi i k).symm

omit [MeasurableSpace X] in
/-- The scalar coordinate of the reference score is the corresponding
entry of the normalized gradient. -/
theorem referenceScore_component (he : Orthonormal ℝ e) (i : Fin N) (j : Fin d)
    (z : ℝ × (Fin N → X)) :
    ⟪referenceScore e r P i z, e j⟫ = (P z.1).grad j (z.2 i) / r z.1 (z.2 i) := by
  simp [referenceScore, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he]

theorem integrable_matrixScoreTerm (he : Orthonormal ℝ e)
    (hV : ∀ (i : Fin N) k, MemLp (matrixFluctuation ν r P i k) ∞ μ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (referenceScore e r P i) 2 μ) (i : Fin N) :
    Integrable (matrixScoreTerm ν r P e (u - referenceScore e r P) i) μ := by
  unfold matrixScoreTerm
  refine integrable_finset_sum univ fun k _ => ?_
  let j := finProdFinEquiv.symm k
  have h₁ := (hv i).inner_const (𝕜 := ℝ) (e j.1)
  have h₂ := ((hu i).sub (hv i)).inner_const (𝕜 := ℝ) (e j.2)
  have h := (h₁.integrable_mul h₂).mul_of_top_left (hV i k)
  simpa only [Pi.mul_apply, Pi.sub_apply, referenceScore_component he, matrixDirections,
    real_inner_smul_right, j] using h

/-- Spatial boundedness of the matrix coefficient is uniform in the
particle count. Measurability in time is a separate requirement. -/
theorem matrixFluctuation_bound {s K : ℝ} (hK : 0 ≤ K)
    [IsProbabilityMeasure (referenceLaw ν r s)]
    (hm : ∀ k, Measurable (Function.uncurry ((P s).V k)))
    (hb : ∀ k x y, |(P s).V k x y| ≤ K)
    (i : Fin N) (k : Fin (d * d)) (x : Fin N → X) :
    |matrixFluctuation ν r P i k (s, x)| ≤ 2 * K := by
  have h := (rowFluctuation_spec (μ := referenceLaw ν r s) (hm k) hK (hb k)).2.1
  rw [matrixFluctuation, empiricalRowMean, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
    div_le_iff₀ (Nat.cast_pos.mpr i.pos : (0 : ℝ) < N)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h (x i) (x j)).trans_eq ?_)
  simp [mul_comm]

end JabinWang
