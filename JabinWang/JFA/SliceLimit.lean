import JabinWang.JFA.SliceTail

/-!
# Lower semicontinuity of the Boltzmann entropy at all traces

The entropy relative to a probability reference is weakly lower
semicontinuous. The correction for the volume density converges by
the uniform logarithmic moment.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal
variable {Y I : Type*} [MeasurableSpace Y] {m : Measure Y} {p : Y → ℝ}
    {B E : ℝ} {u : I → Y → ℝ} {l : Filter I} [l.NeBot]
    {G : Weighting m}

theorem probability_lower [IsProbabilityMeasure m] (hp : Density m p)
    (hu : ∀ i, Density m (u i)) (hw : Weak m l u p)
    (hf : ∀ i, Integrable (boltz (u i)) m) (hb : ∀ i, H m (u i) ≤ E) :
    Integrable (boltz p) m ∧ Lower l (fun i => H m (u i)) (H m p) := by
  let q : Y → ℝ := fun _ => 1
  have hq : ∀ᵐ y ∂m, 0 < q y := ae_of_all _ fun _ => zero_lt_one
  have hqm : (∫ y, q y ∂m) = 1 := by simp [q]
  have ht (φ : Y → ℝ) (hφ : Measurable φ) (hC : ∃ C, ∀ y, |φ y| ≤ C) :
      Lower l (fun i => H m (u i)) (entropyTest m p q φ) := by
    obtain ⟨C,hC⟩ := hC
    refine Lower.of_minorant (((hw φ (top_of_abs hφ hC)).add_const 1).sub_const
      (∫ y, q y * Real.exp (φ y) ∂m)) fun i => ?_
    have h := entropyTest_le (hu i).ae_nonneg hq (hu i).mass hqm
      (by simpa only [q,div_one] using hf i) hφ ⟨C,hC⟩
    simpa only [q,div_one] using h
  have hi := (entropy_of_test_bound hp.ae_nonneg hq hp.mass hqm hp.measurable
    measurable_const (B := E) fun φ hφ hC => (ht φ hφ hC).bound (Eventually.of_forall hb)).1
  refine ⟨by simpa only [q,div_one] using hi,?_⟩
  intro b hb'
  obtain ⟨φ,hφ,hC,hbφ⟩ := exists_entropyTest_gt hp.ae_nonneg hq hp.mass hqm hi
    hp.measurable measurable_const (a := b) (by simpa only [q,div_one] using hb')
  exact ht φ hφ hC b hbφ

theorem slice_lower (hg : Density m G.g) (hs : ∀ i, Slice G (u i) E B)
    (hp : Density m p) (hw : Weak m l u p) :
    Slice G p E B ∧ Lower l (fun i => H m (u i)) (H m p) := by
  letI : IsProbabilityMeasure G.base := hg.probability
  have hu i := (hs i).toDensity
  have htail := moment_limit hp hu hw G.logSq_measurable G.logSq_nonneg
    fun i => (hs i).tail
  have ht := correction_tendsto hp hu hw (fun i => (hs i).tail) htail
  obtain ⟨hi,hl⟩ := probability_lower (G.scale_density hp)
    (fun i => G.scale_density (hu i)) (G.weak_scale hw)
    (fun i => (hs i).relative.1) (fun i => (hs i).relative_le)
  rw [G.integrable,G.boltz_scale] at hi
  have hf : Integrable (boltz p) m := by
    have h := hi.add (htail.log_integrable hp)
    simpa only [Pi.add_def,sub_add_cancel] using h
  have he : H G.base (G.scale p) + correction G p = H m p := by
    unfold H correction
    rw [G.integral,G.boltz_scale,integral_sub hf (htail.log_integrable hp),sub_add_cancel]
  have h' := hl.add (Lower.of_tendsto ht)
  have hlow : Lower l (fun i => H m (u i)) (H m p) := by
    simpa only [he,fun i => (hs i).relative.2,sub_add_cancel] using h'
  exact ⟨⟨hp,hf,hlow.bound (Eventually.of_forall fun i => (hs i).entropy),htail⟩,hlow⟩

theorem slice_compact {U : Ultrafilter I} (hg : Density m G.g)
    (hs : ∀ i, Slice G (u i) E B) :
    ∃ p, Slice G p E B ∧ Weak m U u p ∧ Lower U (fun i => H m (u i)) (H m p) := by
  obtain ⟨p,hp,hw⟩ := slice_limit (U := U) hg hs
  exact ⟨p,(slice_lower hg hs hp hw).1,hw,(slice_lower hg hs hp hw).2⟩

end
end JabinWang.JFA.Split
