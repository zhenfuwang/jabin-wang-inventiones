import JabinWang.WeakScoreIdentity
import JabinWang.ComparisonLogTerm

/-!
# The signed error of a comparison density in the entropy identity
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

/-- Integrated error made by testing against a positive density that
need not solve the mean-field equation. Its sign is retained so that
the heat operator can pass to a distributional limit. -/
noncomputable def residual (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) (e : Fin d → E)
    (R : ReferenceEquation (Cell d) E) (σ s : ℝ) : ℝ :=
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
  (∫ z, liftRatio N r (materialEquation P e R).dt z ∂μ) +
    (∫ z, liftSum N R.divF z ∂μ) + (∫ z, liftSum N R.divMean z ∂μ) -
    σ * ∫ z, liftRatio N r R.lap z ∂μ

/-- Data from the particle equation and its weak gradient, before
imposing any evolution on the comparison density. The scalar J is an
additional velocity action on the logarithmic test family. -/
structure Step (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (u : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (P : ℝ → InteractionFields (Cell d) d) (R : ReferenceEquation (Cell d) E)
    (T : LiouvilleTests (Cell d) E N d) (τ s δ : ℝ) (J : ℝ := 0) : Prop where
  particle : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)
  actions : KernelActions (torusVolume d) ρ r u e P (materialEquation P e R) s δ
  trace : ∀ᵐ z ∂particleLaw (Measure.pi fun _ => torusVolume d) ρ s, ∀ i : Fin N,
    R.lap z.1 (z.2 i) = ∑ j : Fin d, (P z.1).hess (finProdFinEquiv (j, j)) (z.2 i)
  weak : WeakTesting (Measure.pi fun _ => torusVolume d) ρ u τ s T.admissible
    (fun S => liouvilleDrift (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)
      (torusVolume d) r P e u (materialEquation P e R) T S + J)
  closure : LogTestClosure (torusVolume d) ρ r P e (materialEquation P e R) T s
  gradient : WeakGradientTesting (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u T

variable {T : LiouvilleTests (Cell d) E N d} {δ J : ℝ}

theorem Step.matrix (h : Step ρ r u e P R T τ s δ J) (hK : 0 ≤ K)
    (hr : ∀ a ∈ Icc 0 s, (∀ x, 0 < r a x) ∧ Measurable (r a) ∧ (∫ x, r a x ∂torusVolume d) = 1)
    (hP : ∀ a ∈ Icc 0 s, (P a).FirstOrderBounds K G) (i : Fin N) (k : Fin (d*d)) :
    MemLp (matrixFluctuation (torusVolume d) r P i k) ∞
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) := by
  refine memLp_top_of_bound (h.actions.matrix i k) (2 * K) ?_
  filter_upwards [particleLaw_time (Measure.pi fun _ => torusVolume d) ρ s] with z hz
  obtain ⟨hrp, _, hr1⟩ := hr z.1 hz
  haveI : IsProbabilityMeasure (referenceLaw (torusVolume d) r z.1) :=
    isProbabilityMeasure_withDensity_of_mass (fun x => (hrp x).le) hr1
  rw [Real.norm_eq_abs]
  exact matrixFluctuation_bound hK (hP z.1 hz).matrix_meas (hP z.1 hz).matrix_bound i k z.2

set_option maxHeartbeats 650000 in
/-- Both the entropy defect and the reference equation error enter
with coefficient one before normalization. -/
theorem Step.identity (h : Step ρ r u e P R T τ s δ J)
    (hs : 0 ≤ s) (he : Orthonormal ℝ e) (hK : 0 ≤ K)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ a x, 0 ≤ ρ a x)
    (hr : ∀ a ∈ Icc 0 s, (∀ x, 0 < r a x) ∧ Measurable (r a) ∧ (∫ x, r a x ∂torusVolume d) = 1)
    (hP : ∀ a ∈ Icc 0 s, (P a).FirstOrderBounds K G)
    (h0 : EntropyEndpoint (Measure.pi fun _ => torusVolume d) (ρ 0) (productDensity N (r 0)))
    (hend : EntropyEndpoint (Measure.pi fun _ => torusVolume d) (ρ s) (productDensity N (r s)))
    {D : ℝ}
    (hd : let m := Measure.pi (fun _ : Fin N => torusVolume d)
          let μ := particleLaw m ρ s
          logPairing m (ρ s) (ρ s) + D = logPairing m (ρ 0) (ρ 0) -
            (∫ z, liftSum N R.divF z ∂μ) - δ - τ * scoreEnergy μ u) (σ : ℝ) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    let b := referenceScore (N := N) e r P
    let H := fun a => particleEntropy (torusVolume d) (ρ a) (r a)
    let I := reducedInteraction (torusVolume d) ρ r u e P
    (∀ i, MemLp (b i) 2 μ) ∧ IntervalIntegrable I volume 0 s ∧
      H s + (D + (residual ρ r P e R σ s + J)) / N =
        H 0 + (∫ a in (0 : ℝ)..s, I a) + scoreDiffusion μ u b σ τ / N := by
  intro μ b H I
  have hV := h.matrix hK hr hP
  have hc (i : Fin N) : MemLp (vectorCorrection (torusVolume d) r P e i) 2 μ :=
    (h.actions.empirical i).sub (h.actions.mean i)
  obtain ⟨htest, _, hb, hH⟩ := h.closure.test_add he h.particle h.actions.drift hc hV h.weak
  obtain ⟨_, hparts⟩ := h.closure.laplacian h.particle h.gradient h.trace
  obtain ⟨hi, hint⟩ := integrated_interaction hs he hm hp hr h.particle hb
    h.actions.empirical h.actions.mean hV hH h.actions.empirical_div h.actions.mean_div
  have hz : scoreCross μ (materialEquation P e R).lift b = 0 := by
    simp [scoreCross, ReferenceEquation.lift, materialEquation]
  refine ⟨hb, hint, ?_⟩
  dsimp only [μ, b] at hz
  rw [hz, zero_add] at htest
  simp only [materialEquation] at hparts hi
  dsimp only [H, particleEntropy, I, μ, b, residual]
  rw [normalizedRelativeEntropy_split hend, normalizedRelativeEntropy_split h0, ← hi, hparts,
    scoreDiffusion, scoreEnergy_sub h.particle hb, ← add_div, ← add_div, ← add_div]
  refine congrArg (· / (N : ℝ)) ?_
  dsimp only at hd
  linarith only [hd, htest]

end RoughReference

end JabinWang
