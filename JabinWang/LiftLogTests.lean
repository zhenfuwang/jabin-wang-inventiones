import JabinWang.LiouvilleTest

/-!
# Lifting one-particle approximations to the logarithmic test

Each coordinate may have its own marginal law. Pullback along the coordinate
projections and finite summation recover the traces and time derivative.
Only the matching summand contributes to a spatial gradient or Hessian.
-/

namespace JabinWang
open MeasureTheory Finset Filter InteractionFields
open scoped RealInnerProductSpace ENNReal Topology

namespace LpApproximation

variable {Ω Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [NormedAddCommGroup E]
  {μ : Measure Ω} {p : ℝ≥0∞}

/-- Composition with the map defining a marginal preserves strong convergence. -/
theorem pullback {π : Ω → Y} {g : ℕ → Y → E} {a : Y → E}
    (h : LpApproximation (μ.map π) p g a) (hπ : Measurable π) :
    LpApproximation μ p (fun n => g n ∘ π) (a ∘ π) := by
  refine ⟨fun n => (h.terms n).comp_of_map hπ.aemeasurable,
    h.limit.comp_of_map hπ.aemeasurable, ?_⟩
  refine h.converges.congr' (Eventually.of_forall fun n => ?_)
  have heq := eLpNorm_map_measure (p := p) ((h.terms n).sub h.limit).1 hπ.aemeasurable
  exact heq

/-- Move the density of a trace measure to the integrand in L¹. -/
theorem weight_one {ρ a : Ω → ℝ} {g : ℕ → Ω → ℝ}
    (h : LpApproximation (μ.withDensity fun x => ENNReal.ofReal (ρ x)) 1 g a)
    (hm : Measurable ρ) (hρ : ∀ x, 0 ≤ ρ x) :
    LpApproximation μ 1 (fun n x => ρ x * g n x) (fun x => ρ x * a x) := by
  have hi {f : Ω → ℝ} (hf : MemLp f 1 (μ.withDensity fun x => ENNReal.ofReal (ρ x))) :
      MemLp (fun x => ρ x * f x) 1 μ := by
    have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (ρ x) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    rw [memLp_one_iff_integrable] at hf ⊢
    simpa only [ENNReal.toReal_ofReal (hρ _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal hfin).mp hf
  refine ⟨fun n => hi (h.terms n), hi h.limit, h.converges.congr' ?_⟩
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm,
    lintegral_withDensity_eq_lintegral_mul₀' hm.ennreal_ofReal.aemeasurable
      ((h.terms n).sub h.limit).aestronglyMeasurable.enorm]
  simp only [Pi.mul_apply, Pi.sub_apply, ← mul_sub, enorm_mul, Real.enorm_eq_ofReal (hρ _)]

theorem sum_one {ι : Type*} {g : ι → ℕ → Ω → ℝ} {a : ι → Ω → ℝ}
    (s : Finset ι) (h : ∀ i, LpApproximation μ 1 (g i) (a i)) :
    LpApproximation μ 1 (fun n x => ∑ i ∈ s, g i n x) (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact .const MemLp.zero
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i).add_one ih

end LpApproximation

variable {X E : Type*} {N d : ℕ}

/-- One-particle data for a test and its first and second derivatives. -/
structure ParticleTest (X E : Type*) (d : ℕ) where
  value : ℝ → X → ℝ
  dt : ℝ × X → ℝ
  grad : ℝ × X → E
  hessian : Fin (d * d) → ℝ × X → ℝ

/-- Projection onto the time and position of particle `i`. -/
def timePosition (i : Fin N) (z : ℝ × (Fin N → X)) : ℝ × X := (z.1, z.2 i)

/-- Sum the values of the same test at all particle positions. -/
noncomputable def ParticleTest.lift (T : ParticleTest X E d) (N : ℕ) :
    TestData (Fin N → X) E N where
  value t x := ∑ i, T.value t (x i)
  dt z := ∑ i, T.dt (timePosition i z)
  grad i := T.grad ∘ timePosition i

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-particle logarithmic data whose lifts occur in the Liouville test. -/
noncomputable def ParticleTest.logData (r : ℝ → X → ℝ) (P : ℝ → InteractionFields X d)
    (e : Fin d → E) (R : ReferenceEquation X E) : ParticleTest X E d where
  value t x := Real.log (r t x)
  dt z := R.dt z.1 z.2 / r z.1 z.2
  grad z := ∑ k, ((P z.1).grad k z.2 / r z.1 z.2) • e k
  hessian k z :=
    let j := finProdFinEquiv.symm k
    let v := ∑ l, ((P z.1).grad l z.2 / r z.1 z.2) • e l
    (P z.1).hess k z.2 / r z.1 z.2 - ⟪v, e j.2⟫ * ((P z.1).grad j.1 z.2 / r z.1 z.2)

variable [MeasurableSpace X] {ν : Measure X} {ρ : ℝ → (Fin N → X) → ℝ} {s : ℝ}
  {r : ℝ → X → ℝ} {P : ℝ → InteractionFields X d} {e : Fin d → E}
  {R : ReferenceEquation X E} {A : LiouvilleTests X E N d}

/-- It suffices to approximate the one-particle logarithm and its derivatives
under the actual endpoint and space-time marginals of each particle.
The lifted sums must be admissible with the indicated diagonal Hessian blocks. -/
theorem LogTestClosure.of_marginals (S : ℕ → ParticleTest X E d)
    (hρ : ∀ q ∈ ({0, s} : Set ℝ), Measurable (ρ q) ∧ ∀ x, 0 ≤ ρ q x)
    (hr : ∀ q ∈ ({0, s} : Set ℝ), ∀ x, 0 < r q x)
    (hadm : ∀ n, A.admissible ((S n).lift N))
    (hblock : ∀ n i k, A.hessian ((S n).lift N) i k = (S n).hessian k ∘ timePosition i)
    (htr : ∀ q ∈ ({0, s} : Set ℝ), ∀ i : Fin N,
      LpApproximation (((Measure.pi (fun _ : Fin N => ν)).withDensity
        (fun x => ENNReal.ofReal (ρ q x))).map (fun x => x i)) 1
        (fun n => (S n).value q) (fun x => Real.log (r q x)))
    (hder : ∀ i : Fin N,
      let μ := (particleLaw (Measure.pi fun _ => ν) ρ s).map (timePosition i)
      let T := ParticleTest.logData r P e R
      LpApproximation μ 1 (fun n => (S n).dt) T.dt ∧
      LpApproximation μ 2 (fun n => (S n).grad) T.grad ∧
      ∀ k, LpApproximation μ 1 (fun n => (S n).hessian k) (T.hessian k)) :
    LogTestClosure ν ρ r P e R A s := by
  have hm (i : Fin N) : Measurable (timePosition (X := X) i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨fun n => (S n).lift N, hadm, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have h (i : Fin N) := ((htr q hq i).pullback (measurable_pi_apply i)).weight_one
      (hρ q hq).1 (hρ q hq).2
    have hlog (x : Fin N → X) := log_productDensity (a := r q) (x := x) (fun i => hr q hq (x i))
    simp only [ParticleTest.lift, hlog, mul_sum]
    exact LpApproximation.sum_one univ h
  · exact LpApproximation.sum_one univ fun i => (hder i).1.pullback (hm i)
  · exact fun i => (hder i).2.1.pullback (hm i)
  · intro i k
    simp_rw [hblock]
    exact ((hder i).2.2 k).pullback (hm i)

end JabinWang
