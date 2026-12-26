import JabinWang.LiouvilleTest
import JabinWang.WeakDivergence

/-!
# The signed interaction in the weak entropy balance

After testing the two vector divergences against the density, their
difference pairs the particle score with the centered vector potential.
Subtracting the force replaces the particle score by the relative score.
-/

namespace JabinWang
open MeasureTheory Finset Set InteractionFields
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

theorem scoreCross_correction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v w m : Fin N → Ω → E}
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (hw : ∀ i, MemLp (w i) 2 μ) (hm : ∀ i, MemLp (m i) 2 μ) :
    scoreCross μ (u - v) (w - m) = scoreCross μ u w - scoreCross μ u m -
      scoreCross μ (w - m) v := by
  unfold scoreCross
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hs : MemLp ((w - m) i) 2 μ := (hw i).sub (hm i)
  have he (x : Ω) : ⟪(u - v) i x, (w - m) i x⟫ =
      (⟪u i x, w i x⟫ - ⟪u i x, m i x⟫) - ⟪(w - m) i x, v i x⟫ := by
    rw [Pi.sub_apply u, Pi.sub_apply, inner_sub_left, real_inner_comm (v i x)]
    simp only [Pi.sub_apply, inner_sub_right]
  simp_rw [he]
  have hi := integrable_score_inner (hu i) (hw i)
  have hj := integrable_score_inner (hu i) (hm i)
  have hd : Integrable (fun x => ⟪u i x, w i x⟫ - ⟪u i x, m i x⟫) μ := hi.sub hj
  rw [integral_sub hd (integrable_score_inner hs (hv i)), integral_sub hi hj]

variable {X : Type*} [MeasurableSpace X] {d : ℕ} {ν : Measure X} [IsProbabilityMeasure ν]
  {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {e : Fin d → E}
  {P : ℝ → InteractionFields X d} {u : Fin N → ℝ × (Fin N → X) → E} {t : ℝ}

/-- The empirical divergence is normalized by one factor of `N` in `D`.
The same convention applies to the mean divergence `B`. -/
theorem integrated_interaction {D B : ℝ}
    (ht : 0 ≤ t) (he : Orthonormal ℝ e) (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hr : ∀ s ∈ Icc 0 t, (∀ x, 0 < r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => ν) ρ t))
    (hv : ∀ i, MemLp (referenceScore e r P i) 2 (particleLaw (Measure.pi fun _ => ν) ρ t))
    (hw : ∀ i, MemLp (empiricalPotential e P i) 2 (particleLaw (Measure.pi fun _ => ν) ρ t))
    (hb : ∀ i, MemLp (meanPotential ν r P e i) 2 (particleLaw (Measure.pi fun _ => ν) ρ t))
    (hV : ∀ i k, MemLp (matrixFluctuation ν r P i k) ∞ (particleLaw (Measure.pi fun _ => ν) ρ t))
    (hH : ∀ i k, Integrable (weightedLogDerivative r P e u i k)
      (particleLaw (Measure.pi fun _ => ν) ρ t))
    (hd : DensityDivergencePairing (Measure.pi fun _ => ν) ρ t u (empiricalPotential e P) D)
    (hB : DensityDivergencePairing (Measure.pi fun _ => ν) ρ t u (meanPotential ν r P e) B) :
    let μ := particleLaw (Measure.pi fun _ => ν) ρ t
    (B - D - forceCorrection μ ν r P e u) / N =
        (∫ q in (0 : ℝ)..t, reducedInteraction ν ρ r u e P q) ∧
      IntervalIntegrable (reducedInteraction ν ρ r u e P) volume 0 t := by
  intro μ
  have ha := integrable_matrixScoreTerm he hV hu hv
  obtain ⟨hmat, hcurv⟩ := matrixAction_eq hV hH ha
  obtain ⟨hi, hit⟩ := reducedInteraction_integral (ν := ν) (ρ := ρ) (r := r)
    (P := P) (e := e) (u := u) ht hm hp hr ha hcurv
    (fun i => integrable_score_inner ((hu i).sub (hv i)) ((hw i).sub (hb i)))
  refine ⟨?_, hit⟩
  rw [hi, scoreCross_correction hu hv hw hb, ← hd.score hm hp, ← hB.score hm hp]
  unfold forceCorrection vectorCorrection
  dsimp only [μ]
  rw [hmat]
  ring

end JabinWang
