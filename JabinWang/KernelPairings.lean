import JabinWang.MeanDivergence
import JabinWang.BoundedKernelActions

/-!
# Particle actions of a negative Sobolev kernel

The empirical divergence is interpreted by testing the bounded vector
potential against the weak density gradient. The mean divergence uses
the same vector field, convolved with the reference density.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ K D c M : ℝ}

noncomputable def empiricalDivergence (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (u : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (P : ℝ → InteractionFields (Cell d) d) (s : ℝ) : ℝ :=
  -scoreCross (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u (empiricalPotential e P)

/-- Both divergence pairings and all the integrability facts used by
Lemma 2 follow from the score and the one-particle equations. -/
theorem SobolevReference.kernelActions_of_integrable (h : SobolevReference r v P Q R t c M)
    (ht : 0 < t) (hs : s ∈ Icc 0 t) (hc : 0 < c) (he : Orthonormal ℝ e)
    (hdt : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume))
    (a : ℝ → Cell d → ℝ) (V : ℝ → Cell d → E)
    (hk : KernelSplit κ W U K) (hW : ∀ q, (P q).V = translatedMatrix W)
    (hU : ∀ q, (P q).U = fun j x y => U j (x - y))
    (hd : ∀ᵐ q ∂volume.restrict (Icc 0 t), R.divMean q = meanDivergence U P q)
    (hf : Measurable (Function.uncurry R.divF)) (hb : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hscore : CoordinateScore (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u e)
    (hv : ∀ i, MemLp (fun z => V z.1 (z.2 i)) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    KernelActions (torusVolume d) ρ v u e Q { R with dt := a, drift := V } s
      (empiricalDivergence ρ u e P s) := by
  haveI : IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) :=
    particleLaw_finite hm hp (fun q hq => hmass q (Icc_subset_Icc_right hs.2 hq))
  obtain ⟨hi, hmean⟩ := h.meanPairing_of_integrable ht hs hc hdt hk hU hd hu hscore
  have ha : empiricalPotential (N := N) e P = empiricalPotential e Q := by
    funext i z
    simp only [empiricalPotential, h.fields.vector]
  rw [empiricalDivergence, ha]
  refine kernelActions_of_fields (K := K) hs he hm hp hmass hu h.slab.measurable
    ?_ ?_ ?_ ?_ ?_ hv ?_ hi hmean
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    exact ⟨ae_of_all _ fun x => hc.le.trans ((h.density q hq).1 x), (h.density q hq).2⟩
  · intro k
    simp only [h.fields.matrix, hW]
    exact (translatedMatrix_measurable hk.matrix_meas k).comp measurable_snd
  · intro q k x y
    rw [h.fields.matrix, hW]
    exact translatedMatrix_bound hk.matrix_bound _ _ _
  · intro j
    simp only [h.fields.vector, hU]
    exact (hk.vector_meas j).comp
      ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))
  · intro q j x y
    rw [h.fields.vector, hU]
    exact hk.vector_bound j _
  · unfold liftSum
    refine integrable_finset_sum Finset.univ fun i _ => Integrable.of_bound
      (hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable
      D ?_
    filter_upwards [particleLaw_time (Measure.pi fun _ => torusVolume d) ρ s] with z hz
    exact hb _ (Icc_subset_Icc_right hs.2 hz) _

/-- Recover the original actions with an unchanged drift and time derivative. -/
theorem SobolevReference.kernelActions (h : SobolevReference r v P Q R t c M)
    (ht : 0 < t) (hs : s ∈ Icc 0 t) (hc : 0 < c) (hM : 0 ≤ M)
    (he : Orthonormal ℝ e) (heq : SlabEquation v Q R e σ t)
    (hk : KernelSplit κ W U K) (hW : ∀ q, (P q).V = translatedMatrix W)
    (hU : ∀ q, (P q).U = fun j x y => U j (x - y))
    (hd : ∀ᵐ q ∂volume.restrict (Icc 0 t), R.divMean q = meanDivergence U P q)
    (hf : Measurable (Function.uncurry R.divF)) (hb : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (hscore : CoordinateScore (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) u e)
    (hv : ∀ i, MemLp (R.lift i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    KernelActions (torusVolume d) ρ v u e Q R s (empiricalDivergence ρ u e P s) := by
  obtain ⟨B, hB⟩ := heq.timeGrowth
  have hdt := locallyIntegrable_of_timeGrowth h.slab.time h.fields.hess h.fields.periodic
    hM (ae_of_all _ h.fields.hessian_bound) hB
  exact h.kernelActions_of_integrable ht hs hc he hdt R.dt R.drift hk hW hU hd hf hb
    hm hp hmass hu hscore hv

end JabinWang
