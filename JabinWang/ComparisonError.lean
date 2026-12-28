import JabinWang.ComparisonSource

/-!
# The signed residual as a difference of heat pairings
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

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open SingularFlow

theorem Profile.heat_integrable (h : Profile r c G) (q : ℝ → (Fin N → Cell d) → ℝ)
    (σ s : ℝ) [IsFiniteMeasure (particleLaw (jointVolume N d) q s)] :
    Integrable (movingSum N (heatOperator σ (fun z => Real.log (r z.1 z.2))))
      (particleLaw (jointVolume N d) q s) := by
  have ht := particleLaw_time (jointVolume N d) q s
  unfold heatOperator
  rw [moving_sub]
  exact (moving_integrable (fun i => ((Profile.time_test h.log_test).top ht i).integrable
    le_top)).sub (moving_integrable fun i => (h.log_test.lap_integrable ht i).const_mul σ)

set_option maxHeartbeats 650000 in
theorem Profile.residual_eq {T : LiouvilleTests (Cell d) E N d} {δ J : ℝ}
    (h : Profile r c G) (hs : s ∈ Icc 0 t)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hK : 0 ≤ K) (hv : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    [IsFiniteMeasure (particleLaw (jointVolume N d) q s)]
    (hstep : Step q r u e (fields W U r) (velocityData W U r e F f) T τ s δ J) (σ : ℝ) :
    let p := Function.uncurry r
    residual q r (fields W U r) e (velocityData W U r e F f) σ s =
      error q κ e F f σ p (heatOperator σ (fun z => Real.log (p z))) (testGradient p) s := by
  intro p
  let P := fields W U r
  let R := velocityData W U r e F f
  let μ := particleLaw (jointVolume N d) q s
  let L := movingSum N (heatOperator σ (fun z => Real.log (p z)))
  let H := movingSum N (prescribed κ e F f σ p (testGradient p))
  let A := liftRatio N r (materialEquation P e R).dt
  let B := liftSum N R.divF
  let D := liftSum N R.divMean
  let Z := liftRatio N r R.lap
  have hV := hstep.matrix hK (fun a _ =>
    ⟨h.pos a, (h.slice a).1.continuous.measurable, h.mass a⟩) (fun a _ => h.bounds hv a)
  have hc (i : Fin N) : MemLp (vectorCorrection (torusVolume d) r P e i) 2 μ :=
    (hstep.actions.empirical i).sub (hstep.actions.mean i)
  have hA : Integrable A μ :=
    (hstep.closure.test_add he hstep.particle hstep.actions.drift hc hV hstep.weak).2.1
  have hB : Integrable B μ := hstep.actions.external
  have hD : Integrable D μ := hstep.actions.convolution
  have hZ : Integrable Z μ :=
    (hstep.closure.laplacian hstep.particle hstep.gradient hstep.trace).1
  have hL : Integrable L μ := h.heat_integrable q σ s
  have heq : (fun z => A z + B z + D z - σ * Z z) =ᵐ[μ] fun z => L z - H z := by
    have hdiv : ∀ᵐ z ∂(volume.restrict (Icc 0 t)).prod (volume : Measure (Cell d)),
        R.divF z.1 z.2 = f z.2 :=
      Measure.quasiMeasurePreserving_snd.ae hF.distributional.externalField.boundedDiv_eq
    filter_upwards [particleLaw_ae_timePosition q hs hdiv] with z hz
    simp only [A, B, D, Z, L, H, liftSum, liftRatio, movingSum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : R.divF z.1 (z.2 i) = f (z.2 i) := hz i
    rw [hf]
    exact h.residual_point he hk hd hv F f σ z.1 (z.2 i)
  have hi := ((hA.add hB).add hD).sub (hZ.const_mul σ)
  have hH : Integrable H μ :=
    (hL.sub hi).congr (heq.mono fun z hz => by
      change L z - (A z + B z + D z - σ * Z z) = H z
      dsimp only at hz
      rw [hz, sub_sub_cancel])
  change (∫ z, A z ∂μ) + (∫ z, B z ∂μ) + (∫ z, D z ∂μ) - σ * (∫ z, Z z ∂μ) =
    (∫ z, L z ∂μ) - ∫ z, H z ∂μ
  erw [← integral_add hA hB, ← integral_add (hA.add hB) hD, ← integral_const_mul,
    ← integral_sub ((hA.add hB).add hD) (hZ.const_mul σ), ← integral_sub hL hH]
  exact integral_congr_ae heq

end RoughReference

end JabinWang
