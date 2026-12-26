import JabinWang.SpaceTimeParticle
import JabinWang.MovingIntegrals
import JabinWang.MovingSlices
import JabinWang.DriftTime

/-!
# Moving tests from the joint space-time equation

The smooth test is the sum of copies of one time-dependent function.
Its time derivative, drift and diffusion are first evaluated on the
spatial law, then integrated up to almost every endpoint. This gives
the weak time balance used in the entropy proof.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {κ : KernelDistribution d} {σN t : ℝ} {T : TestData (Fin N → Cell d) E N}

/-- Continuity of the time derivative and of the diagonal Hessian entries. -/
private theorem moving_continuous (he : Orthonormal ℝ e)
    (hT : (torusTests N e).admissible T) :
    Continuous (Function.uncurry T.value) ∧ Continuous T.dt ∧
      ∀ i j, Continuous ((torusTests N e).hessian T i (finProdFinEquiv (j, j))) := by
  obtain ⟨f, hf, _, rfl⟩ := hT
  have hc (i : Fin N) : Continuous (timePosition (X := Cell d) i) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  refine ⟨(movingSum_smooth N hf).continuous, ?_, fun i j => ?_⟩
  · change Continuous (fun z => ∑ i : Fin N, fderiv ℝ f (timePosition i z) (1, 0))
    exact continuous_finset_sum Finset.univ fun i _ =>
      ((hf.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := ((1, 0) : ℝ × Cell d)))).comp (hc i)
  · rw [torusTests_hessian he]
    simp only [classicalTest, Equiv.symm_apply_apply]
    exact (smooth_partial (smooth_partial hf j) j).continuous.comp (hc i)

private theorem balance_of_terms {p a b c A B C : ℝ → ℝ} (ht : 0 ≤ t)
    (hp : IntervalIntegrable p volume 0 t)
    (ha : IntervalIntegrable a volume 0 t) (hb : IntervalIntegrable b volume 0 t)
    (hc : IntervalIntegrable c volume 0 t)
    (hA : ∀ s ∈ Icc 0 t, A s = ∫ q in (0 : ℝ)..s, a q)
    (hB : ∀ᵐ s ∂volume.restrict (Icc 0 t), B s = ∫ q in (0 : ℝ)..s, b q)
    (hC : ∀ s ∈ Icc 0 t, C s = ∫ q in (0 : ℝ)..s, c q)
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η t = 0 →
      (∫ s in (0 : ℝ)..t, (p s - p 0) * deriv η s) =
        -(∫ s in (0 : ℝ)..t, (a s + b s + σN * c s) * η s)) :
    WeakTimeBalance p (fun s => A s + B s + σN * C s) t := by
  refine ⟨hp, _, (ha.add hb).add (hc.const_mul σN), ?_, hw⟩
  filter_upwards [hB, ae_restrict_mem measurableSet_Icc] with s hs hst
  have hsub : uIcc 0 s ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst.1, uIcc_of_le ht]
    exact Icc_subset_Icc_right hst.2
  rw [intervalIntegral.integral_add ((ha.add hb).mono_set hsub) ((hc.const_mul σN).mono_set hsub),
    intervalIntegral.integral_add (ha.mono_set hsub) (hb.mono_set hsub),
    intervalIntegral.integral_const_mul, hA s hst, hs, hC s hst]

private theorem moving_balance (ht : 0 ≤ t) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hT : (torusTests N e).admissible T)
    (hD : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      kernelParticleDrift (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) F κ e T =
        ∫ q in (0 : ℝ)..s, kernelParticleDrift (particleSlice ρ q) F κ e T)
    (hb : IntervalIntegrable (fun s => kernelParticleDrift (particleSlice ρ s) F κ e T)
      volume 0 t)
    (hw : let m := Measure.pi (fun _ : Fin N => torusVolume d)
          let H := (torusTests N e).hessian T
          let L := fun z => ∑ i, ∑ j : Fin d, H i (finProdFinEquiv (j, j)) z
          let p := fun s => (∫ x, ρ s x * T.value s x ∂m)
          let g := fun s => (∫ x, ρ s x * T.dt (s, x) ∂m) +
            kernelParticleDrift (particleSlice ρ s) F κ e T + σN * (∫ x, ρ s x * L (s, x) ∂m)
          ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η t = 0 →
            (∫ s in (0 : ℝ)..t, (p s - p 0) * deriv η s) = -(∫ s in (0 : ℝ)..t, g s * η s)) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    WeakTimeBalance (fun s => (∫ x, ρ s x * T.value s x ∂m))
      (fun s => let μ := particleLaw m ρ s
                (∫ z, T.dt z ∂μ) + kernelParticleDrift μ F κ e T +
                  σN * testTrace μ ((torusTests N e).hessian T)) t := by
  intro m
  let H := (torusTests N e).hessian T
  let L := fun z => ∑ i, ∑ j : Fin d, H i (finProdFinEquiv (j, j)) z
  haveI : IsFiniteMeasure (particleLaw m ρ t) := particleLaw_finite hm hp hmass
  obtain ⟨hv, ha, hH⟩ := moving_continuous he hT
  have hL : Continuous L := continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => hH i j
  have hcont {g : ℝ × (Fin N → Cell d) → ℝ} (hc : Continuous g) :=
    (particleLaw_integral (m := m) ht hm hp (continuous_particle_integrable hc)).2
  refine balance_of_terms (A := fun s => ∫ z, T.dt z ∂particleLaw m ρ s)
    (B := fun s => kernelParticleDrift (particleLaw m ρ s) F κ e T)
    (C := fun s => testTrace (particleLaw m ρ s) H) ht
    (hcont (g := fun z => T.value z.1 z.2) hv) (hcont ha) hb (hcont hL) ?_ hD ?_ hw
  · intro s hst
    haveI : IsFiniteMeasure (particleLaw m ρ s) := particleLaw_finite hm hp
      (fun q hq => hmass q (Icc_subset_Icc_right hst.2 hq))
    exact (particleLaw_integral (m := m) hst.1 hm hp (continuous_particle_integrable ha)).1
  · intro s hst
    haveI : IsFiniteMeasure (particleLaw m ρ s) := particleLaw_finite hm hp
      (fun q hq => hmass q (Icc_subset_Icc_right hst.2 hq))
    exact particle_trace_time hm hp hst.1 hH

/-- Restriction of the joint space-time equation to moving sums, with
the interaction evaluated on the time-integrated particle law. -/
theorem SpaceTimeParticleEquation.moving (h : SpaceTimeParticleEquation ρ e F κ σN t)
    (ht : 0 ≤ t) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hD : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ T, (torusTests N e).admissible T →
      kernelParticleDrift (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) F κ e T =
        ∫ q in (0 : ℝ)..s, kernelParticleDrift (particleSlice ρ q) F κ e T) :
    MovingKernelEquation ρ e F κ σN t := by
  intro T hT
  obtain ⟨f, hf, hf', rfl⟩ := hT
  have hd (s : ℝ) : kernelConfiguration ρ e F κ (fun y => movingSum N f (s, y)) s =
      kernelParticleDrift (particleSlice ρ s) F κ e ((classicalTest e f).lift N) :=
    kernelParticleDrift_congr ρ s (movingSum_grad N e hf s)
  obtain ⟨hb, hw⟩ := h _ (movingSum_smooth N hf) (movingSum_periodic N hf')
  have ha : (torusTests N e).admissible ((classicalTest e f).lift N) := ⟨f, hf, hf', rfl⟩
  refine moving_balance ht he hm hp hmass ha (hD.mono fun _ hs => hs _ ha) ?_ ?_
  · simpa only [hd] using hb
  · intro m H L p g η hη ht'
    have hw' := hw η hη ht'
    simp only [hd, movingSum_dt N e hf, movingSum_laplacian N he hf] at hw'
    exact hw'

end JabinWang
