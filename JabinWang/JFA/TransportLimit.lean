import JabinWang.JFA.InitialEvent

/-!
# Almost sure empirical convergence under deterministic transport

Only the normalized entropies of the initial laws are summed. The
systems of different particle counts can have any joint distribution.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Split
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open Real TopologicalSpace

variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    {m : Measure Z} [SigmaFinite m] {f q : Z → ℝ} {L : ℝ}
    {D : ∀ n, Shuffle (iid m n)} {p : ∀ n, (Fin n → Z) → ℝ}
    (h : ∀ᶠ n in atTop, TransportBound (D n) f q L)
    (hL : 0 < L) (hf : Density m f) (hq : Density m q)
    (hp : ∀ᶠ n in atTop, Density (iid m n) (p n))
    (hs : ∑' n, particleKL m (p n) f ≠ ∞)

include h hL hf hq hp hs

theorem transport_weak :
    deviation (fun n => lawOfDensity (iid m n) (p n))
      (fun n x => sampleLaw hq.asProbability n ((D n).fwd x))
      (empiricalRate (fun n => particleKL m (p n) f)) ≤ 𝓝 hq.asProbability := by
  apply weak_of_tests
  intro φ hm hb ε hε
  let a := ε^2 / (8*L)
  refine ⟨a⁻¹ + (1+exp (2+√2/L))/a^2,by unfold a; positivity,?_⟩
  filter_upwards [h,hp,eventually_gt_atTop 0] with n hn hp' hn'
  have hi : particleKL m (p n) f ≠ ∞ :=
    ne_top_of_le_ne_top hs (ENNReal.le_tsum n)
  simp only [sampleLaw_coe _ hn',not_lt]
  exact hn.tail hn' hf hq hL hp' hi hm hb hε

theorem transport_ae [PseudoMetrizableSpace Z] [SeparableSpace Z]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ∀ n, Ω → Fin n → Z}
    (hx : ∀ᶠ n in atTop, MeasurePreserving (X n) μ (lawOfDensity (iid m n) (p n))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => sampleLaw hq.asProbability n ((D n).fwd (X n ω)))
      atTop (𝓝 hq.asProbability) :=
  deviation_ae hx (transport_weak h hL hf hq hp hs) (u := id)
    tendsto_id (empiricalRate_summable hs)


end
end JabinWang.JFA
