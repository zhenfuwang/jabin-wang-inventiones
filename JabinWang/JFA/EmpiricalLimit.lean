import JabinWang.JFA.EmpiricalWeak

/-!
# From Theorem 2 to empirical measures on a common probability space

All assertions concern a fixed observation time. The subsequence is
independent of that time. A summable bound on the per-particle entropy
gives convergence of the entire sequence with probability one.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
  {m : Measure Z} [SigmaFinite m] {T : ℝ}
  {P : ∀ N : ℕ, ℝ → (Fin N → Z) → ℝ} {q : ℝ → Z → ℝ} (h : Chaos m P q T)
  (hp : ∀ᶠ N in atTop, ∀ t ∈ Icc 0 T, Density (iid m N) (P N t))
  (hq : ∀ t ∈ Icc 0 T, Density m (q t))

include h hp hq

/-- Weak convergence in probability without a coupling across particle counts. -/
theorem Chaos.empirical_probability {t : ℝ} (ht : t ∈ Icc 0 T)
    {s : Set (ProbabilityMeasure Z)} (hs : s ∈ 𝓝 (hq t ht).asProbability) :
    Tendsto (fun N => lawOfDensity (iid m N) (P N t)
      {x | sampleLaw (hq t ht).asProbability N x ∉ s}) atTop (𝓝 0) :=
  empirical_probability_limit (hp.mono fun _ hN => hN t ht) (hq t ht) h.relative
    (Eventually.of_forall fun _ => le_iSup₂_of_le t ht le_rfl) hs

variable [PseudoMetrizableSpace Z] [SeparableSpace Z] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Chaos.empirical_along {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hs : Summable (fun n => |empiricalRate (fun N => uniformKL m (P N) q T) (u n)|))
    {t : ℝ} (ht : t ∈ Icc 0 T) {X : ∀ N, Ω → Fin N → Z}
    (hx : ∀ᶠ N in atTop, MeasurePreserving (X N) μ (lawOfDensity (iid m N) (P N t))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => sampleLaw (hq t ht).asProbability (u n) (X (u n) ω))
      atTop (𝓝 (hq t ht).asProbability) :=
  deviation_ae hx (empirical_weak (hp.mono fun _ hN => hN t ht) (hq t ht) h.relative
    (Eventually.of_forall fun _ => le_iSup₂_of_le t ht le_rfl)) hu hs

/-- The same deterministic subsequence works at each fixed time and for
every coupling with the stated one-time distributions. The exceptional
null set may depend on the observation time. -/
theorem Chaos.empirical_subsequence (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ t, ∀ ht : t ∈ Icc 0 T, ∀ X : ∀ N, Ω → Fin N → Z,
      (∀ᶠ N in atTop, MeasurePreserving (X N) μ (lawOfDensity (iid m N) (P N t))) →
      ∀ᵐ ω ∂μ, Tendsto (fun n => sampleLaw (hq t ht).asProbability (u n) (X (u n) ω))
        atTop (𝓝 (hq t ht).asProbability) := by
  obtain ⟨u,hu,hs⟩ := summable_extraction (empiricalRate_limit h.relative)
  exact ⟨u,hu,fun _ ht _ hx => h.empirical_along hp hq hu.tendsto_atTop hs ht hx⟩

/-- With summable normalized entropy there is no need to extract.
No independence assumption across different N is made. -/
theorem Chaos.empirical_ae (hs : ∑' N, uniformKL m (P N) q T ≠ ∞)
    {t : ℝ} (ht : t ∈ Icc 0 T) {X : ∀ N, Ω → Fin N → Z}
    (hx : ∀ᶠ N in atTop, MeasurePreserving (X N) μ (lawOfDensity (iid m N) (P N t))) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => sampleLaw (hq t ht).asProbability N (X N ω))
      atTop (𝓝 (hq t ht).asProbability) :=
  h.empirical_along hp hq (u := id) tendsto_id (empiricalRate_summable hs) ht hx

end
end JabinWang.JFA
