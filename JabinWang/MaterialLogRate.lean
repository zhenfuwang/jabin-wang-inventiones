import JabinWang.LogWeights

/-!
# The space-time integrand for the logarithmic comparison

The material derivative incorporates the reference velocity. The
remaining interaction is the centered one, paired with the first and
second derivatives of the logarithmic test.
-/

namespace JabinWang
open MeasureTheory Finset InteractionFields
open scoped RealInnerProductSpace ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rate of the unnormalized pairing with log of the reference product. -/
noncomputable def materialLogRate (v : ℝ → Cell d → ℝ)
    (u : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (P : ℝ → InteractionFields (Cell d) d) (R : ReferenceEquation (Cell d) E)
    (σN : ℝ) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  let ν := torusVolume d
  let w := referenceScore (N := N) e v P
  liftRatio N v (materialEquation P e R).dt z +
    ((∑ i, ⟪vectorCorrection ν v P e i z, w i z⟫) -
      ∑ i, ∑ k, matrixFluctuation ν v P i k z * weightedLogDerivative v P e u i k z) -
    σN * ∑ i, ⟪u i z, w i z⟫

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {u : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {v : ℝ → Cell d → ℝ} {P : ℝ → InteractionFields (Cell d) d}
  {R : ReferenceEquation (Cell d) E} {t σ σN δ K G : ℝ}

theorem materialLogRate_integral {μ : Measure (ℝ × (Fin N → Cell d))}
    (ht : Integrable (liftRatio N v (materialEquation P e R).dt) μ)
    (hu : ∀ i, MemLp (u i) 2 μ) (hw : ∀ i, MemLp (referenceScore e v P i) 2 μ)
    (hc : ∀ i, MemLp (vectorCorrection (torusVolume d) v P e i) 2 μ)
    (hV : ∀ i k, MemLp (matrixFluctuation (torusVolume d) v P i k) ∞ μ)
    (hH : ∀ i k, Integrable (weightedLogDerivative v P e u i k) μ) :
    Integrable (materialLogRate v u e P R σN) μ ∧
    (∫ z, materialLogRate v u e P R σN z ∂μ) =
      (∫ z, liftRatio N v (materialEquation P e R).dt z ∂μ) +
      forceCorrection μ (torusVolume d) v P e u - σN * scoreCross μ u (referenceScore e v P) := by
  let a (i : Fin N) k z :=
    matrixFluctuation (torusVolume d) v P i k z * weightedLogDerivative v P e u i k z
  have ha (i k) : Integrable (a i k) μ := (hH i k).mul_of_top_right (hV i k)
  have hb (i) : Integrable (fun z => ∑ k, a i k z) μ :=
    integrable_finset_sum univ fun k _ => ha i k
  have hi := integrable_finset_sum univ fun i _ => hb i
  have hj := integrable_finset_sum univ fun i _ => integrable_score_inner (hc i) (hw i)
  have hl := integrable_finset_sum univ fun i _ => integrable_score_inner (hu i) (hw i)
  refine ⟨(ht.add (hj.sub hi)).sub (hl.const_mul σN), ?_⟩
  dsimp only [materialLogRate]
  erw [integral_sub (ht.add (hj.sub hi)) (hl.const_mul σN), integral_add ht (hj.sub hi),
    integral_sub hj hi, integral_const_mul,
    integral_finset_sum univ (fun i _ => integrable_score_inner (hc i) (hw i)),
    integral_finset_sum univ (fun i _ => hb i),
    integral_finset_sum univ (fun i _ => integrable_score_inner (hu i) (hw i))]
  have he : (∑ i, ∫ z, ∑ k, a i k z ∂μ) =
      matrixAction μ (torusVolume d) v P (weightedLogDerivative v P e u) :=
    sum_congr rfl fun i _ => integral_finset_sum univ fun k _ => ha i k
  erw [he]
  rfl

theorem WeakLiouvilleStep.material_pairing {T : LiouvilleTests (Cell d) E N d}
    (h : WeakLiouvilleStep (torusVolume d) ρ v u e P (materialEquation P e R) T σ σN t δ)
    (he : Orthonormal ℝ e) (hK : 0 ≤ K)
    (hv : ∀ s ∈ Set.Icc 0 t, (∀ x, 0 < v s x) ∧ Measurable (v s) ∧
      (∫ x, v s x ∂torusVolume d) = 1)
    (hP : ∀ s ∈ Set.Icc 0 t, (P s).FirstOrderBounds K G) :
    let m := Measure.pi fun _ : Fin N => torusVolume d
    logPairing m (ρ t) (productDensity N (v t)) - logPairing m (ρ 0) (productDensity N (v 0)) =
      ∫ z, materialLogRate v u e P R σN z ∂particleLaw m ρ t := by
  intro m
  let μ := particleLaw m ρ t
  have hV := h.bounded_matrix hK hv hP
  have hc (i : Fin N) : MemLp (vectorCorrection (torusVolume d) v P e i) 2 μ :=
    (h.empirical i).sub (h.mean i)
  obtain ⟨heq, hdt, hw, hH⟩ := h.closure.test he h.particle h.drift hc hV h.weak
  have hz : scoreCross μ (materialEquation P e R).lift (referenceScore e v P) = 0 := by
    simp [scoreCross, ReferenceEquation.lift, materialEquation]
  rw [heq, hz, zero_add]
  exact (materialLogRate_integral hdt h.particle hw hc hV hH).2.symm

end JabinWang
