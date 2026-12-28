import JabinWang.LiouvilleTest

/-!
# Passing an extra scalar action through logarithmic testing
-/

namespace JabinWang

open MeasureTheory Finset Filter InteractionFields
open scoped RealInnerProductSpace ENNReal Topology

variable {X E : Type*} {N d : ℕ}
variable [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure X} {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ}
  {e : Fin d → E} {P : ℝ → InteractionFields X d} {R : ReferenceEquation X E}
  {u : Fin N → ℝ × (Fin N → X) → E} {s σN : ℝ} {A : LiouvilleTests X E N d}

/-- The correction is constant on the admissible family. For the
logarithm of a smooth profile, this family consists of the single lift
and the correction may depend on the profile and the terminal time. -/
theorem LogTestClosure.test_add {J : ℝ}
    (h : LogTestClosure ν ρ r P e R A s) (he : Orthonormal ℝ e)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hb : ∀ i, MemLp (R.lift i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hc : ∀ i, MemLp (vectorCorrection ν r P e i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hV : ∀ i k, MemLp (matrixFluctuation ν r P i k) ∞ (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hw : WeakTesting (Measure.pi fun _ => ν) ρ u σN s A.admissible
      (fun S => liouvilleDrift (particleLaw (Measure.pi fun _ => ν) ρ s) ν r P e u R A S + J)) :
    let m := Measure.pi (fun _ : Fin N => ν)
    let μ := particleLaw m ρ s
    let v := referenceScore (N := N) e r P
    logPairing m (ρ s) (productDensity N (r s)) - logPairing m (ρ 0) (productDensity N (r 0)) =
      (∫ z, liftRatio N r R.dt z ∂μ) + (scoreCross μ R.lift v + forceCorrection μ ν r P e u + J) -
        σN * scoreCross μ u v ∧
    Integrable (liftRatio N r R.dt) μ ∧ (∀ i, MemLp (v i) 2 μ) ∧
      ∀ i k, Integrable (weightedLogDerivative r P e u i k) μ := by
  obtain ⟨S, hS, htr, ht, hg, hH⟩ := h
  obtain ⟨hma, hint⟩ := matrixAction_limit (g := fun n => (S n).grad)
    (H := fun n => A.hessian (S n)) he hu hV hg hH
  have hforce := (tendsto_scoreCross (w := fun n => (S n).grad) hc hg).sub hma
  have hdrift := (tendsto_scoreCross (w := fun n => (S n).grad) hb hg).add hforce
  have hd := tendsto_scoreCross (w := fun n => (S n).grad) hu hg
  have hr := (ht.integral.add (hdrift.add_const J)).sub (hd.const_mul σN)
  have hl := (htr s (by simp)).integral.sub (htr 0 (by simp)).integral
  exact ⟨tendsto_nhds_unique_of_eventuallyEq hl hr (Eventually.of_forall fun n => hw _ (hS n)),
    memLp_one_iff_integrable.mp ht.limit, fun i => (hg i).limit, hint⟩

end JabinWang
