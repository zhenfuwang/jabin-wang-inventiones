import JabinWang.ParticleSection
import JabinWang.FisherVersion
import JabinWang.CompactDrift

/-!
# Fisher information under change of density on a single time slice
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
/-- Particle score minus reference score. Only the value on the chosen
time slice is used in any of the following integrals. -/
noncomputable def sliceResidual (u : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (r : Cell d → ℝ) (g : Fin d → Cell d → ℝ)
    (i : Fin N) (z : ℝ × (Fin N → Cell d)) : E :=
  u i z - ∑ j, RelativeFlow.score r g j (z.2 i) • e j

/-- Relative Fisher information per particle at a fixed time. -/
noncomputable def sliceFisher (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (u : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r : Cell d → ℝ) (g : Fin d → Cell d → ℝ) (s : ℝ) : ℝ :=
  scoreEnergy (particleSlice ρ s) (sliceResidual u e r g) / N

theorem sliceResidual_inner (he : Orthonormal ℝ e)
    (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) :
    ⟪sliceResidual u e r g i z, e j⟫ =
      component u e i j z - RelativeFlow.score r g j (z.2 i) := by
  simp [sliceResidual, component, inner_sub_left, sum_inner, real_inner_smul_left,
    orthonormal_iff_ite.mp he]

theorem sliceFisher_eq {v : ℝ → Cell d → ℝ} (hm : Measurable (ρ s))
    (hp : ∀ x, 0 ≤ ρ s x) :
    sliceFisher ρ (densityScore ρ w) e (v s) (canonicalGrad v s) s = fisherRate ρ w e v s := by
  unfold sliceFisher scoreEnergy fisherRate spatialFisher
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [integral_particleSlice hm hp]
  rfl

theorem ParticleTestingData.sections {F : Cell d → E}
    (h : ParticleTestingData ρ w e F T) (he : Orthonormal ℝ e)
    (ha : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      absoluteKL (Measure.pi fun _ => torusVolume d) (ρ s) ≠ ∞) :
    ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), ParticleSection ρ (densityScore ρ w) e s := by
  have hf := fisherGradient_of_joint h.measurable h.nonneg h.mass he h.fisher h.gradient
  filter_upwards [ha, jointScore_particleSlice h.measurable h.nonneg hf h.gradient,
    densityScore_particleSlice h.measurable h.nonneg hf,
    ae_restrict_mem measurableSet_Icc] with s hs hj hu ht
  exact ⟨h.measurable.comp measurable_prodMk_left, h.nonneg s, h.mass s ht, hs, hj, hu⟩

namespace ParticleSection

theorem residual_mem (h : ParticleSection ρ u e s) (hr : RelativeFlow.State r g c G)
    (i : Fin N) : MemLp (sliceResidual u e r g i) 2 (particleSlice ρ s) := by
  haveI := h.probability
  have ht := sum_memLp_top (e := e) fun j =>
    h.scored.observed_top (hr.score_obs j).measurable (hr.score_bound j) i
  exact (h.energy i).sub (ht.mono_exponent le_top)

theorem tilted_fisher (h : ParticleSection ρ u e s) (hr : RelativeFlow.State r g c G) :
    (∀ i, Integrable (fun x => density ρ s r x * ‖sliceResidual u e r g i (s,x)‖ ^ 2)
      (Measure.pi fun _ => law r)) ∧
    relativeFisher (law r) (density ρ s r) (fun i x => sliceResidual u e r g i (s,x)) =
      sliceFisher ρ u e r g s := by
  have he (i : Fin N) := h.change hr (fun z => ‖sliceResidual u e r g i z‖ ^ 2)
  refine ⟨fun i => (he i).2.mpr ?_, ?_⟩
  · exact (h.residual_mem hr i).integrable_norm_pow (p := 2) (by decide)
  · exact congrArg (· / (N : ℝ)) (sum_congr rfl fun i _ => (he i).1)

end ParticleSection
end JabinWang
