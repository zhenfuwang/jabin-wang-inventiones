import JabinWang.EntropyStrongLimit
import JabinWang.ClosedRelativeBalance

/-!
# Strong time traces without a lower bound on the particle density

At a continuity point of the entropy the weak time trace gives a
strong trace. For the original law this is an essential limit. For
the selected representative it is an ordinary limit in the interval.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {t s : ℝ}

/-- The two limit statements at the same prescribed density. -/
structure StrongTraceAt (ρ q : ℝ → (Fin N → Cell d) → ℝ) (t s : ℝ)
    (p : (Fin N → Cell d) → ℝ) : Prop where
  selected : Tendsto (fun u => eLpNorm (q u - p) 1 (Measure.pi fun _ => torusVolume d))
    (𝓝[Icc 0 t] s) (𝓝 0)
  original : Tendsto (fun u => eLpNorm (ρ u - p) 1 (Measure.pi fun _ => torusVolume d))
    (traceFilter t s) (𝓝 0)

variable {B : ℝ → ℝ}

theorem ClosedTraces.finite_density (h : ClosedTraces ρ q (fun _ _ => 1) t B)
    (hs : s ∈ Icc 0 t) :
    FiniteEntropyDensity (Measure.pi fun _ => torusVolume d) (q s) := by
  refine ⟨ae_of_all _ (h.nonneg s), h.mass s hs, ?_⟩
  simpa [productDensity] using (h.estimate s hs).integrable

theorem ClosedTraces.strong_of_entropy_continuous
    (h : ClosedTraces ρ q (fun _ _ => 1) t B)
    (ht : 0 < t) (hs : s ∈ Icc 0 t) (hj : s = t → JointLimit ρ q t)
    (hc : ContinuousWithinAt (fun u =>
      logPairing (Measure.pi fun _ => torusVolume d) (q u) (q u)) (Icc 0 t) s) :
    StrongTraceAt ρ q t s (q s) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hw (φ) (hφ : BoundedObservable φ) :
      ContinuousWithinAt (fun u => ∫ x, q u x * φ x ∂m) (Icc 0 t) s := by
    rcases hs.2.eq_or_lt with hst | hst
    · exact (hj hst).continuous ht hφ.measurable hφ.bounded s hs
    refine (jointLimit_interior_continuous h.localLimit hφ.measurable hφ.bounded
      s ⟨hs.1, hst⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hst)]
      with u hu hut
    exact ⟨hu.1, hut⟩
  have ha : ∀ᶠ u in 𝓝[Icc 0 t] s, FiniteEntropyDensity m (q u) ∧ Measurable (q u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact ⟨h.finite_density hu, h.measurable.of_uncurry_left⟩
  have hl := tendsto_l1_of_entropy (h.finite_density hs) h.measurable.of_uncurry_left
    ha (fun φ hφ => (hw φ hφ).tendsto) hc.tendsto
  refine ⟨hl, (hl.mono_left (traceFilter_le t s)).congr' ?_⟩
  filter_upwards [h.agree.filter_mono (show traceFilter t s ≤ ae (volume.restrict (Icc 0 t))
    from inf_le_right)] with u hu
  exact eLpNorm_congr_ae (hu.sub (ae_eq_refl _))

theorem StrongTraceAt.congr {p p' : (Fin N → Cell d) → ℝ} (h : StrongTraceAt ρ q t s p)
    (he : p =ᵐ[Measure.pi (fun _ => torusVolume d)] p') : StrongTraceAt ρ q t s p' := by
  constructor
  · exact h.selected.congr' (Eventually.of_forall fun u =>
      eLpNorm_congr_ae ((ae_eq_refl (q u)).sub he))
  · exact h.original.congr' (Eventually.of_forall fun u =>
      eLpNorm_congr_ae ((ae_eq_refl (ρ u)).sub he))

end JabinWang
