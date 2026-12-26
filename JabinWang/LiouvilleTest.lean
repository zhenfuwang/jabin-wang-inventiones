import JabinWang.LogTestLimit

/-!
# Testing the Liouville equation against the log product

The admissible test class and its second derivatives are parameters.
For those tests the matrix part of the drift is defined by distributional
duality. Its coefficient is bounded, even when the divergence is singular.
The log product need only belong to the indicated weighted closure.
-/

namespace JabinWang
open MeasureTheory Finset Filter InteractionFields
open scoped RealInnerProductSpace ENNReal Topology

variable {X E : Type*} {N d : ℕ}

/-- Spatial and time derivatives supplied with the one-particle equation. -/
structure ReferenceEquation (X E : Type*) where
  dt : ℝ → X → ℝ
  lap : ℝ → X → ℝ
  divF : ℝ → X → ℝ
  divMean : ℝ → X → ℝ
  drift : ℝ → X → E

/-- The admissible tests for (6) together with their spatial Hessian entries. -/
structure LiouvilleTests (X E : Type*) (N d : ℕ) where
  admissible : TestData (Fin N → X) E N → Prop
  hessian : TestData (Fin N → X) E N → Fin N → Fin (d * d) → ℝ × (Fin N → X) → ℝ

/-- The reference drift repeated at each particle. -/
def ReferenceEquation.lift (R : ReferenceEquation X E) (i : Fin N)
    (z : ℝ × (Fin N → X)) : E := R.drift z.1 (z.2 i)

variable [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure X} {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ}
  {e : Fin d → E} {P : ℝ → InteractionFields X d} {R : ReferenceEquation X E}
  {u : Fin N → ℝ × (Fin N → X) → E} {s σN : ℝ} {A : LiouvilleTests X E N d}

/-- The vector correction is empirical minus mean field. -/
noncomputable def vectorCorrection (ν : Measure X) (r : ℝ → X → ℝ)
    (P : ℝ → InteractionFields X d) (e : Fin d → E) : Fin N → ℝ × (Fin N → X) → E :=
  empiricalPotential e P - meanPotential ν r P e

/-- Distributional form of the drift in (6). The derivative falls on
the product of the density and the gradient of the test. -/
noncomputable def liouvilleDrift (μ : Measure (ℝ × (Fin N → X))) (ν : Measure X)
    (r : ℝ → X → ℝ) (P : ℝ → InteractionFields X d) (e : Fin d → E)
    (u : Fin N → ℝ × (Fin N → X) → E) (R : ReferenceEquation X E)
    (A : LiouvilleTests X E N d) (T : TestData (Fin N → X) E N) : ℝ :=
  scoreCross μ R.lift T.grad +
    (scoreCross μ (vectorCorrection ν r P e) T.grad -
      matrixAction μ ν r P (weightedTestDerivative e u T.grad (A.hessian T)))

/-- Empirical correction to the logarithmic test, with one normalization
already included in the empirical averages. -/
noncomputable def forceCorrection (μ : Measure (ℝ × (Fin N → X))) (ν : Measure X)
    (r : ℝ → X → ℝ) (P : ℝ → InteractionFields X d) (e : Fin d → E)
    (u : Fin N → ℝ × (Fin N → X) → E) : ℝ :=
  scoreCross μ (vectorCorrection ν r P e) (referenceScore e r P) -
    matrixAction μ ν r P (weightedLogDerivative r P e u)

/-- Weighted approximation of the logarithmic test. The two traces are
separate from the space-time hypotheses. -/
def LogTestClosure (ν : Measure X) (ρ : ℝ → (Fin N → X) → ℝ) (r : ℝ → X → ℝ)
    (P : ℝ → InteractionFields X d) (e : Fin d → E) (R : ReferenceEquation X E)
    (A : LiouvilleTests X E N d) (s : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => ν)
  let μ := particleLaw m ρ s
  ∃ S : ℕ → TestData (Fin N → X) E N, (∀ n, A.admissible (S n)) ∧
    (∀ q ∈ ({0, s} : Set ℝ), LpApproximation m 1 (fun n x => ρ q x * (S n).value q x)
      (fun x => ρ q x * Real.log (productDensity N (r q) x))) ∧
    LpApproximation μ 1 (fun n => (S n).dt) (liftRatio N r R.dt) ∧
    (∀ i, LpApproximation μ 2 (fun n => (S n).grad i) (referenceScore e r P i)) ∧
    (∀ i k, LpApproximation μ 1 (fun n => A.hessian (S n) i k) (logHessian r P e i k))

/-- The weak test identity before substituting (28). The proof also
recovers the integrability needed for the interaction estimate. -/
theorem LogTestClosure.test
    (h : LogTestClosure ν ρ r P e R A s) (he : Orthonormal ℝ e)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hb : ∀ i, MemLp (R.lift i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hc : ∀ i, MemLp (vectorCorrection ν r P e i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hV : ∀ i k, MemLp (matrixFluctuation ν r P i k) ∞ (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hw : WeakTesting (Measure.pi fun _ => ν) ρ u σN s A.admissible
      (liouvilleDrift (particleLaw (Measure.pi fun _ => ν) ρ s) ν r P e u R A)) :
    let m := Measure.pi (fun _ : Fin N => ν)
    let μ := particleLaw m ρ s
    let v := referenceScore (N := N) e r P
    logPairing m (ρ s) (productDensity N (r s)) - logPairing m (ρ 0) (productDensity N (r 0)) =
      (∫ z, liftRatio N r R.dt z ∂μ) + (scoreCross μ R.lift v + forceCorrection μ ν r P e u) -
        σN * scoreCross μ u v ∧
    Integrable (liftRatio N r R.dt) μ ∧ (∀ i, MemLp (v i) 2 μ) ∧
      ∀ i k, Integrable (weightedLogDerivative r P e u i k) μ := by
  obtain ⟨S, hS, htr, ht, hg, hH⟩ := h
  obtain ⟨hma, hint⟩ := matrixAction_limit (g := fun n => (S n).grad)
    (H := fun n => A.hessian (S n)) he hu hV hg hH
  have hforce := (tendsto_scoreCross (w := fun n => (S n).grad) hc hg).sub hma
  have hdrift := (tendsto_scoreCross (w := fun n => (S n).grad) hb hg).add hforce
  have hd := tendsto_scoreCross (w := fun n => (S n).grad) hu hg
  have hr := (ht.integral.add hdrift).sub (hd.const_mul σN)
  have hl := (htr s (by simp)).integral.sub (htr 0 (by simp)).integral
  exact ⟨tendsto_nhds_unique_of_eventuallyEq hl hr (Eventually.of_forall fun n => hw _ (hS n)),
    memLp_one_iff_integrable.mp ht.limit, fun i => (hg i).limit, hint⟩

end JabinWang
