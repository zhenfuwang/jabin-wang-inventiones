import JabinWang.IntegrableKernel
import JabinWang.CompactFlux

/-!
# Ordinary convolution in the reference equation

On a Sobolev slice, the distributional convolution with an L¹ kernel
equals the integral at every point. The essential bound on the slice
is a consequence of the spatial hypotheses of Theorem 1.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ContDiff

variable {d : ℕ} {ι : Type*} {κ : CellAction d ι} {a : ι} {k p : Cell d → ℝ} {M : ℝ}

theorem KernelDensity.convolution (h : KernelDensity κ a k) (hp : TorusSobolev p M)
    (x : Cell d) :
    Integrable (fun y => k y * p (x - y)) (torusVolume d) ∧
    kernelConvolution κ a p x = ∫ y, k y * p (x - y) ∂torusVolume d := by
  obtain ⟨D, hd⟩ := torusSobolev_iff.mp hp
  have hb := hd.density.essential_bound hd.grad hd.weak.1
  have hf := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hsub : Measurable (fun y => x - y) := measurable_const.sub measurable_id
  refine ⟨h.integrable.mul_of_top_left (memLp_top_of_bound
    (hd.density.measurable.comp hsub).aestronglyMeasurable _
    (ae_restrict_of_ae (hf.ae hb))), ?_⟩
  have ht : Tendsto (fun n => ∫ y, k y * smoothSeq volume p n (x - y) ∂torusVolume d)
      atTop (𝓝 (∫ y, k y * p (x - y) ∂torusVolume d)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖k y‖ * sobolevGradientBound d M)
      (fun n => h.integrable.aestronglyMeasurable.mul
        (((hd.approximation.1 n).1.continuous.measurable.comp hsub).aestronglyMeasurable))
      (h.integrable.norm.mul_const _) (fun n => ae_of_all _ fun y => ?_) ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (smoothSeq_bound_of_ae (sobolevGradientBound_nonneg d M) hb n _) (norm_nonneg _)
    · filter_upwards [ae_restrict_of_ae (hf.ae (smoothSeq_ae hd.density.local))] with y hy
      exact hy.const_mul _
  simp only [kernelConvolution, fun n => h.action _ ((hd.approximation.1 n).reflect x)]
  exact ht.limUnder_eq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Fin d → Cell d → ℝ} {F : Cell d → E} {e : Fin d → E}
  {r : ℝ → Cell d → ℝ} {σ t c : ℝ}

/-- The one-particle velocity in (2), using the ordinary torus convolution. -/
noncomputable def functionVelocity (K : Fin d → Cell d → ℝ) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (s : ℝ) (j : Fin d) (x : Cell d) : ℝ :=
  ⟪F x + ∑ i, (∫ y, K i y * r s (x - y) ∂torusVolume d) • e i, e j⟫

def FunctionFluxEquation (K : Fin d → Cell d → ℝ) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ t : ℝ) : Prop :=
  ∀ φ : ℝ × Cell d → ℝ, ContDiff ℝ ∞ φ → SpacePeriodic φ → CompactTime t φ →
    (∫ s in (0 : ℝ)..t, ∫ x, r s x * deriv (fun q => φ (q, x)) s ∂torusVolume d) +
      (∫ x, r 0 x * φ (0, x) ∂torusVolume d) =
      -(∫ s in (0 : ℝ)..t, cellFluxAction (r s) (functionVelocity K F r e s) σ (fun x => φ (s, x)))

theorem functionFlux_iff_compact {A : KernelDistribution d}
    (hK : ∀ j, KernelDensity A j (K j)) (ht : 0 ≤ t) (hr : TorusReferenceData r t c) :
    FunctionFluxEquation K F r e σ t ↔ CompactFluxEquation A F r e σ t := by
  obtain ⟨M, _, hs⟩ := hr.spatial
  have he (φ : ℝ × Cell d → ℝ) :
      (∫ s in (0 : ℝ)..t, cellFluxAction (r s) (functionVelocity K F r e s) σ (fun x => φ (s, x))) =
       ∫ s in (0 : ℝ)..t, cellFluxAction (r s) (torusVelocity A F r e s) σ (fun x => φ (s, x)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hs] with s h
    have hv : functionVelocity K F r e s = torusVelocity A F r e s := by
      funext j x
      simp only [functionVelocity, torusVelocity, fun i => ((hK i).convolution h x).2]
    rw [hv]
  simp only [FunctionFluxEquation, CompactFluxEquation, FluxTestIdentity, he]

end JabinWang
