import JabinWang.CellConvolution
import JabinWang.KernelFields
import JabinWang.MeanDuality
import JabinWang.ShiftedApproximation
import JabinWang.SobolevReference

/-!
# Divergence pairing for the mean interaction

The reference equation evaluates the mean divergence using the gradient
of the reference density. The entropy inequality pairs the mean potential
with the weak gradient of the particle density. These evaluations agree
by periodic convolution and a smooth approximation of the density.
-/

namespace JabinWang
open MeasureTheory Set Finset InteractionFields
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ K c M : ℝ}

private theorem convolution_measurable {f : Cell d → ℝ} {a : ℝ × Cell d → ℝ}
    (hf : Measurable f) (ha : Measurable a) (i : Fin N) :
    Measurable (fun z : ℝ × (Fin N → Cell d) =>
      ∫ y, f y * a (z.1, z.2 i - y) ∂torusVolume d) := by
  have hm : Measurable (fun z : (ℝ × (Fin N → Cell d)) × Cell d =>
      (z.1.1, z.1.2 i - z.2)) := by fun_prop
  exact ((hf.comp measurable_snd).mul (ha.comp hm)).stronglyMeasurable.integral_prod_right'.measurable

private theorem convolution_bound {f g : Cell d → ℝ} {B : ℝ}
    (hf : ∀ y, |f y| ≤ K) (hg : ∀ y, ‖g y‖ ≤ B) (x : Cell d) :
    ‖∫ y, f y * g (x - y) ∂torusVolume d‖ ≤ K * B := by
  have h (y) : ‖f y * g (x - y)‖ ≤ K * B := by
    rw [norm_mul]
    exact mul_le_mul (hf y) (hg _) (norm_nonneg _) ((abs_nonneg _).trans (hf y))
  simpa using norm_integral_le_of_norm_le_const (ae_of_all (torusVolume d) h)

/-- The mean divergence formula is stable under the choice of Sobolev versions. -/
theorem SobolevReference.meanPairing_of_integrable
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]
    (h : SobolevReference r v P Q R t c M) (ht : 0 < t) (hs : s ∈ Icc 0 t)
    (hc : 0 < c)
    (hdt : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume))
    (hk : KernelSplit κ W U K) (hU : ∀ q, (P q).U = fun j x y => U j (x - y))
    (hd : ∀ᵐ q ∂volume.restrict (Icc 0 t), R.divMean q = meanDivergence U P q)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hscore : CoordinateScore (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u e) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    Integrable (liftSum N R.divMean) μ ∧
      (∫ z, liftSum N R.divMean z ∂μ) = -scoreCross μ u (meanPotential (torusVolume d) v Q e) := by
  intro μ
  have htime : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 t :=
    (particleLaw_time _ ρ s).mono fun _ hz => Icc_subset_Icc_right hs.2 hz
  have hdiv : ∀ᵐ z ∂μ, R.divMean z.1 = meanDivergence U Q z.1 := by
    have ha : ∀ᵐ q ∂volume.restrict (Icc 0 t), R.divMean q = meanDivergence U Q q := by
      filter_upwards [hd, h.fields.meanDivergence_eq U] with q hq hq'
      exact hq.trans hq'.symm
    have hsub : Ioc 0 s ⊆ Icc 0 t := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae_restrict_of_subset hsub ha))
  let A := fun (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) =>
    ∫ y, U j y * (Q z.1).grad j (z.2 i - y) ∂torusVolume d
  let B := fun (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) =>
    ∫ y, U j y * v z.1 (z.2 i - y) ∂torusVolume d
  have ha (i j) (_ : j ∈ Finset.univ) : Integrable (A i j) μ := by
    refine Integrable.of_bound
      (convolution_measurable (hk.vector_meas j) (h.fields.grad j) i).aestronglyMeasurable
      (K * sobolevGradientBound d M) (ae_of_all _ fun z => ?_)
    exact convolution_bound (hk.vector_bound j) (h.fields.gradient_bound z.1 j) _
  have hi (i : Fin N) (_ : i ∈ Finset.univ) : Integrable (fun z => R.divMean z.1 (z.2 i)) μ := by
    refine (integrable_finset_sum univ (ha i)).congr ?_
    filter_upwards [hdiv] with z hz
    rw [hz]
    rfl
  obtain ⟨C, hC⟩ := h.slab.bounded
  have hb (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) : Integrable (fun z => B i j z * ⟪u i z, e j⟫) μ := by
    have hinner : Integrable (fun z => ⟪u i z, e j⟫) μ :=
      ((hu i).integrable (by norm_num)).inner_const _
    exact hinner.bdd_mul'
      (convolution_measurable (hk.vector_meas j) h.slab.measurable i).aestronglyMeasurable
      (htime.mono fun z hz => convolution_bound (hk.vector_bound j) (hC _ hz) _)
  refine ⟨integrable_finset_sum univ hi, ?_⟩
  unfold liftSum
  rw [integral_finset_sum univ hi, scoreCross, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he₁ : (fun z => R.divMean z.1 (z.2 i)) =ᵐ[μ] fun z => ∑ j, A i j z := by
    filter_upwards [hdiv] with z hz
    rw [hz]
    rfl
  have he₂ : (fun z => ⟪u i z, meanPotential (torusVolume d) v Q e i z⟫) =ᵐ[μ]
      fun z => ∑ j, B i j z * ⟪u i z, e j⟫ := by
    filter_upwards [htime] with z hz
    simp only [meanPotential, h.fields.vector, hU, inner_sum, real_inner_smul_right]
    refine sum_congr rfl fun j _ => congrArg (· * ⟪u i z, e j⟫) ?_
    exact integral_reference_sub (hk.vector_per j) (h.slab.periodic _ hz)
      (fun x => hc.le.trans ((h.density _ hz).1 x)) h.slab.measurable.of_uncurry_left _
  rw [integral_congr_ae he₁, integral_congr_ae he₂, integral_finset_sum univ (ha i),
    integral_finset_sum univ (hb i), ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have happ := h.slab.shiftedApproximation (ρ := ρ) ht (fun q _ => h.fields.gradient_bound q)
    (ae_of_all _ h.fields.hessian_bound) hdt h.equation hs j i
  simpa only [A, B, Function.uncurry_apply_pair, mul_comm] using
    coordinateScore_convolution hscore hu j i (hk.vector_meas j) ⟨K, hk.vector_bound j⟩
      h.slab.measurable (h.fields.grad j) happ

/-- The bounded-transport specialization obtains local integrability
from the pointwise growth bound for the time derivative. -/
theorem SobolevReference.meanPairing
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]
    (h : SobolevReference r v P Q R t c M) (ht : 0 < t) (hs : s ∈ Icc 0 t)
    (hc : 0 < c) (hM : 0 ≤ M) (heq : SlabEquation v Q R e σ t)
    (hk : KernelSplit κ W U K) (hU : ∀ q, (P q).U = fun j x y => U j (x - y))
    (hd : ∀ᵐ q ∂volume.restrict (Icc 0 t), R.divMean q = meanDivergence U P q)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hscore : CoordinateScore (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u e) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    Integrable (liftSum N R.divMean) μ ∧
      (∫ z, liftSum N R.divMean z ∂μ) = -scoreCross μ u (meanPotential (torusVolume d) v Q e) := by
  obtain ⟨D, hD⟩ := heq.timeGrowth
  have hdt := locallyIntegrable_of_timeGrowth h.slab.time h.fields.hess h.fields.periodic
    hM (ae_of_all _ h.fields.hessian_bound) hD
  exact h.meanPairing_of_integrable ht hs hc hdt hk hU hd hu hscore

end JabinWang
