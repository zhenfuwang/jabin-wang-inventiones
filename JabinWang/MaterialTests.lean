import JabinWang.MaterialEquation
import JabinWang.IteratedApproximation

/-!
# Testing with the material derivative

Write the regular drift together with the time derivative on the left
of the weak formulation. The change is made on each smooth test before
taking limits. Only integrability of the individual tested terms enters.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def materialTest (R : ReferenceEquation (Cell d) E)
    (T : ParticleTest (Cell d) E d) : ParticleTest (Cell d) E d :=
  { T with dt := fun z => T.dt z + ⟪R.drift z.1 z.2, T.grad z⟫ }

/-- The countable testing family, with the unchanged spatial derivatives. -/
noncomputable def materialTests (N : ℕ) (e : Fin d → E) (R : ReferenceEquation (Cell d) E)
    (S : ℕ → ℕ → ParticleTest (Cell d) E d) : LiouvilleTests (Cell d) E N d :=
  ⟨fun φ => ∃ n m, φ = (materialTest R (S n m)).lift N, (torusTests N e).hessian⟩

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t σ σN s : ℝ}

theorem materialTest_log (r : ℝ → Cell d → ℝ) (P : ℝ → InteractionFields (Cell d) d)
    (e : Fin d → E) (R : ReferenceEquation (Cell d) E) :
    materialTest R (ParticleTest.logData r P e R) =
      ParticleTest.logData r P e (materialEquation P e R) := by
  have h (z : ℝ × Cell d) : (materialTest R (ParticleTest.logData r P e R)).dt z =
      (ParticleTest.logData r P e (materialEquation P e R)).dt z := by
    simp only [materialTest, ParticleTest.logData, materialEquation, inner_sum,
      real_inner_smul_right, add_div, Finset.sum_div]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => by ring)
  exact congrArg (fun a => { ParticleTest.logData r P e R with dt := a }) (funext h)

/-- Transfer the transport term from the drift to the tested time
derivative. Both pairings need only be integrable, so this also
applies to a smooth comparison density with a nonzero residual. -/
theorem material_action (μ : Measure (ℝ × (Fin N → Cell d))) (T : ParticleTest (Cell d) E d)
    (ht : ∀ i : Fin N, Integrable (fun z => T.dt (timePosition i z)) μ)
    (hb : ∀ i : Fin N, Integrable (fun z => ⟪R.lift i z, T.grad (timePosition i z)⟫) μ) :
    (∫ z, ((materialTest R T).lift N).dt z ∂μ) +
        liouvilleDrift μ (torusVolume d) r P e u (materialEquation P e R)
          (torusTests N e) ((materialTest R T).lift N) =
      (∫ z, (T.lift N).dt z ∂μ) +
        liouvilleDrift μ (torusVolume d) r P e u R (torusTests N e) (T.lift N) := by
  have hz : scoreCross μ (materialEquation P e R).lift (T.lift N).grad = 0 := by
    simp [scoreCross, materialEquation, ReferenceEquation.lift]
  have ha : (∫ z, ((materialTest R T).lift N).dt z ∂μ) =
      (∫ z, (T.lift N).dt z ∂μ) + scoreCross μ R.lift (T.lift N).grad := by
    simp only [ParticleTest.lift, materialTest, Finset.sum_add_distrib, timePosition]
    erw [integral_add (integrable_finset_sum Finset.univ fun i _ => ht i)
      (integrable_finset_sum Finset.univ fun i _ => hb i),
      integral_finset_sum Finset.univ (fun i _ => hb i)]
    rfl
  rw [ha, liouvilleDrift, liouvilleDrift, add_assoc]
  change _ + (scoreCross μ R.lift (T.lift N).grad +
    (scoreCross μ (materialEquation P e R).lift (T.lift N).grad + _)) = _
  rw [hz, zero_add]
  rfl

/-- Transfer both test identities on a single set of full time measure. -/
theorem EntropySolutionOnTests.material_steps
    (h : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (ht : 0 ≤ t) (S : ℕ → ℕ → ParticleTest (Cell d) E d)
    (hadm : ∀ n m, (torusTests N e).admissible ((S n m).lift N))
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t), ReferenceAndKernel (torusVolume d)
      ρ r u e P (materialEquation P e R) σ s (δ s))
    (htest : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
      LogTestClosure (torusVolume d) ρ r P e (materialEquation P e R) (materialTests N e R S) s ∧
      ∀ n m i, Integrable (fun z => (S n m).dt (timePosition i z)) μ ∧
        Integrable (fun z => ⟪R.lift i z, (S n m).grad (timePosition i z)⟫) μ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      WeakLiouvilleStep (torusVolume d) ρ r u e P (materialEquation P e R)
        (materialTests N e R S) σ σN s (δ s) := by
  have hw := ae_all_iff.mpr fun n =>
    h.along ht (S := fun m => (S n m).lift N) (hadm n)
  filter_upwards [h.entropy, h.particle, hw, h.dissipation, hdata, htest]
    with s hent hu hs hd hk hcl
  refine ⟨hent, hu, hk.empirical, hk.mean, hk.drift, hk.matrix, hk.external, hk.convolution,
    hk.trace, hk.reference, ?_, hcl.1, hk.empirical_div, hk.mean_div, ?_, hd⟩
  · rintro _ ⟨n, m, rfl⟩
    have ha := material_action (r := r) (P := P) (e := e) (u := u) (R := R)
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) (S n m)
      (fun i => (hcl.2 n m i).1) (fun i => (hcl.2 n m i).2)
    exact ((hs n).1 _ ⟨m, rfl⟩).trans (congrArg (· - _) ha.symm)
  · rintro _ ⟨n, m, rfl⟩
    exact (hs n).2 ((S n m).lift N) ⟨m, rfl⟩

end JabinWang
