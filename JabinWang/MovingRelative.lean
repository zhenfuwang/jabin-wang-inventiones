import JabinWang.ConfigurationTime
import JabinWang.DriftTime

/-!
# Relative coordinates for a moving joint test

A single space-time test can couple all coordinates. Its Hessian on a
time slice is the Hessian of the frozen spatial test. This transfers
the relative-coordinate product rule from the common good slices to a
single action of the distribution on the space-time law.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {φ : ℝ × (Fin N → Cell d) → ℝ}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {s t : ℝ}

/-- The test value, time derivative and all particle gradients. -/
noncomputable def movingTest (e : Fin d → E) (φ : ℝ × (Fin N → Cell d) → ℝ) :
    TestData (Fin N → Cell d) E N where
  value s x := φ (s, x)
  dt z := deriv (fun q => φ (q, z.2)) z.1
  grad i z := (configurationTest e (fun x => φ (z.1, x))).grad i z

private theorem moving_update {g : ℝ × (Fin N → Cell d) → ℝ} (hg : ContDiff ℝ ∞ g)
    (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) :
    spacePartial j (fun w => g (w.1, Function.update z.2 i w.2)) (timePosition i z) =
      jointPartial i j (fun x => g (z.1, x)) z.2 := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin N => Cell d) i
  have he : (fun w : ℝ × Cell d => Function.update z.2 i w.2) =
      fun w => Function.update z.2 i 0 + L w.2 := by
    funext w a
    by_cases ha : a = i
    · subst a
      simp [L]
    · simp [L, ha]
  have hL : HasFDerivAt (fun w : ℝ × Cell d => Function.update z.2 i w.2)
      (L.comp (ContinuousLinearMap.snd ℝ ℝ (Cell d))) (timePosition i z) := by
    rw [he]
    exact (L.hasFDerivAt.comp _ hasFDerivAt_snd).const_add _
  have hf := ((hg.differentiable (by simp) _).hasFDerivAt.comp (timePosition i z)
    (hasFDerivAt_fst.prodMk hL)).fderiv
  have hf' := ((hg.differentiable (by simp) z).hasFDerivAt.comp z.2
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
  unfold spacePartial jointPartial
  rw [show fderiv ℝ (fun w : ℝ × Cell d => g (w.1, Function.update z.2 i w.2))
    (timePosition i z) = _ from hf,
    show fderiv ℝ (fun x => g (z.1, x)) z.2 = _ from hf']
  simp [timePosition, L, spaceAxis]

namespace MovingConfiguration

theorem hessian (h : MovingConfiguration φ) (he : Orthonormal ℝ e)
    (i : Fin N) (k : Fin (d * d)) (z : ℝ × (Fin N → Cell d)) :
    (torusTests N e).hessian (movingTest e φ) i k z =
      (torusTests N e).hessian (configurationTest e (fun x => φ (z.1, x))) i k z := by
  rw [configuration_hessian he (h.slice z.1)]
  have hd := moving_update (smooth_moving_partial h.smooth i (finProdFinEquiv.symm k).1)
    i (finProdFinEquiv.symm k).2 z
  simpa [torusTests, movingTest, configurationTest, sum_inner, real_inner_smul_left,
    orthonormal_iff_ite.mp he, jointPartial] using hd

theorem grad_top (h : MovingConfiguration φ) (e : Fin d → E) (i : Fin N) :
    MemLp ((movingTest e φ).grad i) ⊤
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) :=
  sum_memLp_top (g := fun j z => jointPartial i j (fun x => φ (z.1, x)) z.2)
    (fun j => continuous_particle_top (smooth_moving_partial h.smooth i j).continuous)

theorem weighted_integrable (h : MovingConfiguration φ) (he : Orthonormal ℝ e)
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]
    (hu : ∀ i, MemLp (densityScore ρ w i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s))
    (i : Fin N) (k : Fin (d * d)) :
    Integrable (weightedTestDerivative e (densityScore ρ w) (movingTest e φ).grad
      ((torusTests N e).hessian (movingTest e φ)) i k)
      (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) := by
  let j := finProdFinEquiv.symm k
  have ha := ((hu i).integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j.2)
  have hb := (h.grad_top (ρ := ρ) (s := s) e i).inner_const (𝕜 := ℝ) (e j.1)
  refine (ha.mul_of_top_left hb).add (continuous_particle_integrable ?_)
  change Continuous (fun z => (torusTests N e).hessian (movingTest e φ) i k z)
  simp only [h.hessian he, fun q => configuration_hessian he (h.slice q)]
  exact (smooth_moving_partial (smooth_moving_partial h.smooth i j.1) i j.2).continuous

theorem relativeSlice (h : MovingConfiguration φ) (he : Orthonormal ℝ e)
    (hs : ∀ ψ, JointPeriodicTest ψ → RelativeTestData (particleSlice ρ s) (densityScore ρ w) e
      (configurationTest e ψ)) :
    RelativeTestData (particleSlice ρ s) (densityScore ρ w) e (movingTest e φ) := by
  let T := movingTest e φ
  let S := configurationTest e (fun x => φ (s, x))
  have hg (i) : T.grad i =ᵐ[particleSlice ρ s] S.grad i := by
    filter_upwards [particleSlice_time ρ s] with z hz
    simp only [T, S, movingTest, hz]
  have hd (i k) : weightedTestDerivative e (densityScore ρ w) T.grad
      ((torusTests N e).hessian T) i k =ᵐ[particleSlice ρ s]
      weightedTestDerivative e (densityScore ρ w) S.grad ((torusTests N e).hessian S) i k := by
    filter_upwards [particleSlice_time ρ s, hg i] with z hz hzi
    simp only [weightedTestDerivative, hzi, T, h.hessian he, hz, S]
  obtain ⟨hv, hH, hw⟩ := hs _ (h.slice s)
  refine ⟨fun i => (hv i).ae_eq (hg i).symm, fun i k => (hH i k).congr (hd i k).symm,
    fun i l hil k ψ hψ => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) ((hw i l hil k ψ hψ).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hg i] with z hz
    rw [show (movingTest e φ).grad i z = _ from hz]
  · exact ((hd i k).symm.mul (ae_eq_refl _))

theorem relative (h : MovingConfiguration φ) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hf : ∀ᵐ s ∂volume.restrict (Icc 0 t), FisherData ρ w s)
    (hg : ∀ᵐ s ∂volume.restrict (Icc 0 t), JointGradient ρ w e s)
    (hs : s ∈ Icc 0 t)
    (hu : ∀ i, MemLp (densityScore ρ w i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    RelativeTestData (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)
      (densityScore ρ w) e (movingTest e φ) := by
  haveI := particleLaw_finite hm hp fun q hq => hmass q (Icc_subset_Icc_right hs.2 hq)
  have hH := h.weighted_integrable he hu
  refine ⟨h.grad_top e, hH, fun i l hil k => relativeCoordinate_time hm hp hs
    (((h.grad_top e i).integrable le_top).inner_const (𝕜 := ℝ) (e (finProdFinEquiv.symm k).1))
    (hH i k) ?_⟩
  filter_upwards [relativeTests_particleSlice hm hp hmass he hf hg] with q hq
  exact (h.relativeSlice he fun ψ hψ => hq _ (.inl ⟨ψ, hψ, rfl⟩)).2.2 i l hil k

end MovingConfiguration
end JabinWang
