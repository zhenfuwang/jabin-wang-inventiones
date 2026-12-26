import JabinWang.InteractionTime
import JabinWang.RelativeTime

/-!
# Time integrals of moving tests on the configuration space

Only the compact time interval and the closed unit cells matter to
the particle law. Thus a continuous test is integrable on each initial
interval. In particular we can sum the diagonal Hessian entries under
the integral before disintegrating the diffusion term.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {s : ℝ}
  {g : ℝ × (Fin N → Cell d) → ℝ}

theorem continuous_particle_integrable
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]
    (hg : Continuous g) :
    Integrable g (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s) |>.prod
    (isCompact_Icc (a := (0 : Fin N → Cell d)) (b := 1))).exists_bound_of_continuousOn
      hg.continuousOn
  have hc : ∀ᵐ x ∂torusVolume d, x ∈ Icc (0 : Cell d) 1 := by
    unfold torusVolume
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      with x hx
    exact ⟨fun j => (hx j (mem_univ _)).1, fun j => (hx j (mem_univ _)).2.le⟩
  have ha : ∀ᵐ x ∂m, ∀ i, x i ∈ Icc (0 : Cell d) 1 := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae hc
  have hb : ∀ᵐ z ∂particleLaw m ρ s, ∀ i, z.2 i ∈ Icc (0 : Cell d) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae ha)
  refine Integrable.of_bound hg.measurable.aestronglyMeasurable C ?_
  filter_upwards [particleLaw_time m ρ s, hb] with z ht hz
  exact hC z ⟨ht, fun i => (hz i).1, fun i => (hz i).2⟩

/-- The time primitive of the configuration Laplacian is the sum of
the space-time integrals of the diagonal Hessian entries. -/
theorem particle_trace_time
    [IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)]
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x) (hs : 0 ≤ s)
    {H : Fin N → Fin (d * d) → ℝ × (Fin N → Cell d) → ℝ}
    (hH : ∀ i j, Continuous (H i (finProdFinEquiv (j, j)))) :
    testTrace (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) H =
      ∫ q in (0 : ℝ)..s, ∫ x, ρ q x * (∑ i, ∑ j : Fin d, H i (finProdFinEquiv (j, j)) (q, x))
        ∂Measure.pi fun _ => torusVolume d := by
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (H i (finProdFinEquiv (j, j))) μ := continuous_particle_integrable (hH i j)
  have hj (i : Fin N) (_ : i ∈ Finset.univ) := integrable_finset_sum _ (hi i)
  rw [← (particleLaw_integral hs hm hp (integrable_finset_sum _ hj)).1,
    integral_finset_sum _ hj]
  exact Finset.sum_congr rfl fun i _ => (integral_finset_sum _ (hi i)).symm

end JabinWang
