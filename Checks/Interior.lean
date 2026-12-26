import Checks.FirstOrder
import JabinWang.Theorem1Interior

/-!
# Local time testing and terminal traces

The singular shear gives a fully specified solution with no second
moment of the external field. The second test changes a terminal value
while preserving the limiting uniform law.
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter
open scoped Topology

theorem shear_local {N : ℕ} {t σ : ℝ}
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) :
    ∃ q, InteriorJoint (N := N) (d := 2) (fun _ _ => 1) q t ∧
      TerminalCluster q (q t) t ∧
      (∀ s ∈ Icc 0 t, q s =ᵐ[Measure.pi fun _ => torusVolume 2] (fun _ => 1)) ∧
      ∀ s ∈ Icc 0 t, particleEntropy (torusVolume 2) (q s) (fun _ => 1) ≤ 1 / N := by
  have hk : NegSobolev (0 : KernelDistribution 2) := ⟨0, zero_size (Fin 2)⟩
  have hd : NegSobolev (kernelDiv (0 : KernelDistribution 2)) := by
    have he : kernelDiv (0 : KernelDistribution 2) = 0 := by
      funext i φ
      simp [kernelDiv]
    rw [he]
    exact ⟨0, zero_size Unit⟩
  have hsol := (singularShear_solution N ht.le σ).interior
  have h := theorem1_interior hN ht hσ le_rfl zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
    hk hd (singularShear_current N).1 (uniform_reference 2 t)
    (singularShear_torusFlux hk σ t).1.interior hsol
  obtain ⟨v, q, hv, _, ha, _, hq⟩ := h.traces
  refine ⟨q, hq.toInteriorJoint, hq.terminal, ?_, ?_⟩
  · intro s hs
    exact hq.eq_of_limit hs measurable_const (fun _ => zero_le_one) (hsol.mass s hs)
      (fun _ _ => tendsto_const_nhds)
  · intro s hs
    have hb := (hq.estimate s hs).bound
    rw [hv.eq_of_continuous ht continuousOn_const ha hs] at hb
    have hz := (zero_kernel_split (d := 2)).1
    simpa [FirstOrder.upper, entropyUpperBound, hz, particleEntropy, normalizedRelativeEntropy,
      productDensity] using hb

/-- The cluster of a constant law cannot depend on a single exceptional
time, even if the replacement has no finite entropy. -/
theorem changed_terminal_cluster {N d : ℕ} {t : ℝ} (ht : 0 < t)
    (p : (Fin N → Cell d) → ℝ) :
    let ρ := fun (s : ℝ) x => if s = t then p x else 1
    ρ t = p ∧ EssentialCluster ρ (fun _ => 1) t t ∧
      ∀ w, Measurable w → (∀ x, 0 ≤ w x) →
        (∫ x, w x ∂Measure.pi fun _ => torusVolume d) = 1 →
        EssentialCluster ρ w t t → w =ᵐ[Measure.pi fun _ => torusVolume d] (fun _ => 1) := by
  intro ρ
  have he : ∀ᶠ s in traceFilter t t, ρ s = fun _ => 1 := by
    have hn : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by simp [ae_iff]
    filter_upwards [(ae_restrict_of_ae (s := Icc 0 t) hn).filter_mono
      (show traceFilter t t ≤ ae (volume.restrict (Icc 0 t)) from inf_le_right)] with s hs
    simp [ρ, hs]
  refine ⟨by simp [ρ], ⟨traceFilter t t, traceFilter_neBot ht (right_mem_Icc.mpr ht.le),
    le_rfl, ?_⟩, ?_⟩
  · intro φ _ _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with s hs
    simp only [hs]
  · rintro w hm hp hw ⟨l, hl, hle, hh⟩
    refine eq_of_joint_tests ⟨hm, hp, hw⟩ ⟨measurable_const, fun _ => zero_le_one, by simp⟩ ?_
    intro φ hφ
    refine tendsto_nhds_unique (hh φ hφ.1.continuous.measurable hφ.2.2) (tendsto_const_nhds.congr' ?_)
    filter_upwards [he.filter_mono hle] with s hs
    simp only [hs]

end JabinWang.Checks
