import JabinWang.LiouvilleTest

/-!
# The Laplacian in the logarithmic test

The weak gradient of the particle density is tested against gradients of
admissible tests. The trace of the log Hessian is then obtained as an L¹
limit. This gives both integrability of the Laplacian ratio and the
integration by parts identity in (30).
-/

namespace JabinWang
open MeasureTheory Finset Filter InteractionFields
open scoped RealInnerProductSpace Topology

variable {X E : Type*} {d N : ℕ}

/-- Integrate the trace of each diagonal block of the spatial Hessian. -/
noncomputable def testTrace [MeasurableSpace X] (μ : Measure (ℝ × (Fin N → X)))
    (H : Fin N → Fin (d * d) → ℝ × (Fin N → X) → ℝ) : ℝ :=
  ∑ i, ∑ k : Fin d, ∫ z, H i (finProdFinEquiv (k, k)) z ∂μ

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : ℝ → InteractionFields X d} {r : ℝ → X → ℝ} {e : Fin d → E}
  {R : ReferenceEquation X E} {A : LiouvilleTests X E N d}

/-- Trace the second derivative of the logarithm in orthonormal coordinates. -/
theorem trace_logHessian (z : ℝ × (Fin N → X))
    (hl : ∀ i : Fin N, R.lap z.1 (z.2 i) =
      ∑ k : Fin d, (P z.1).hess (finProdFinEquiv (k, k)) (z.2 i)) :
    liftRatio N r R.lap z =
      (∑ i, ∑ k : Fin d, logHessian r P e i (finProdFinEquiv (k, k)) z) +
      ∑ i, ‖referenceScore e r P i z‖ ^ 2 := by
  rw [liftRatio, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hl i, sum_div, ← real_inner_self_eq_norm_sq]
  conv_rhs =>
    rhs
    rhs
    unfold referenceScore
  simp only [logHessian, Equiv.symm_apply_apply, sum_sub_distrib, inner_sum,
    real_inner_smul_right, mul_comm, sub_add_cancel]

variable [MeasurableSpace X] {ν : Measure X} {ρ : ℝ → (Fin N → X) → ℝ}
  {u : Fin N → ℝ × (Fin N → X) → E} {s : ℝ}

/-- Weak differentiation of the particle density on admissible gradients.
The test itself need not be the logarithm of a product. -/
def WeakGradientTesting (μ : Measure (ℝ × (Fin N → X)))
    (u : Fin N → ℝ × (Fin N → X) → E) (A : LiouvilleTests X E N d) : Prop :=
  ∀ T, A.admissible T → testTrace μ (A.hessian T) = -scoreCross μ u T.grad

/-- Pass the weak gradient identity to the logarithmic test and trace its
Hessian. The reference Laplacian is only identified pointwise. -/
theorem LogTestClosure.laplacian
    (h : LogTestClosure ν ρ r P e R A s)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hgrad : WeakGradientTesting (particleLaw (Measure.pi fun _ => ν) ρ s) u A)
    (htrace : ∀ᵐ z ∂particleLaw (Measure.pi fun _ => ν) ρ s, ∀ i : Fin N,
      R.lap z.1 (z.2 i) = ∑ k : Fin d, (P z.1).hess (finProdFinEquiv (k, k)) (z.2 i)) :
    let μ := particleLaw (Measure.pi fun _ => ν) ρ s
    let v := referenceScore (N := N) e r P
    Integrable (liftRatio N r R.lap) μ ∧
      (∫ z, liftRatio N r R.lap z ∂μ) = scoreEnergy μ v - scoreCross μ u v := by
  intro μ v
  obtain ⟨S, hS, _, _, hg, hH⟩ := h
  have ht : Tendsto (fun n => testTrace μ (A.hessian (S n))) atTop
      (𝓝 (testTrace μ (logHessian r P e))) :=
    tendsto_finset_sum univ fun i _ => tendsto_finset_sum univ fun k _ =>
      (hH i (finProdFinEquiv (k, k))).integral
  have hlim : testTrace μ (logHessian r P e) = -scoreCross μ u v :=
    tendsto_nhds_unique_of_eventuallyEq ht
      (tendsto_scoreCross (w := fun n => (S n).grad) hu hg).neg
      (Eventually.of_forall fun n => hgrad _ (hS n))
  let F (i : Fin N) (k : Fin d) := logHessian r P e i (finProdFinEquiv (k, k))
  have hi (i : Fin N) (k : Fin d) (_ : k ∈ univ) : Integrable (F i k) μ :=
    memLp_one_iff_integrable.mp (hH i _).limit
  have hj (i : Fin N) (_ : i ∈ univ) := integrable_finset_sum univ (hi i)
  have hk (i : Fin N) (_ : i ∈ univ) : Integrable (fun z => ‖v i z‖ ^ 2) μ :=
    (hg i).limit.integrable_norm_pow (p := 2) (by decide)
  have ht' : liftRatio N r R.lap =ᵐ[μ]
      fun z => (∑ i, ∑ k, F i k z) + ∑ i, ‖v i z‖ ^ 2 :=
    htrace.mono fun z hz => trace_logHessian z hz
  have h₁ := integrable_finset_sum univ hj
  have h₂ := integrable_finset_sum univ hk
  refine ⟨(h₁.add h₂).congr ht'.symm, ?_⟩
  rw [integral_congr_ae ht', integral_add h₁ h₂, integral_finset_sum univ hj,
    integral_finset_sum univ hk, sub_eq_add_neg, ← hlim, add_comm]
  exact congrArg (scoreEnergy μ v + ·) (sum_congr rfl fun i _ => integral_finset_sum univ (hi i))

end JabinWang
