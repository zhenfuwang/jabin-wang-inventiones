import JabinWang.ComparisonEnvelope

/-!
# The two stages of approximation of a probability density
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

/-- Smooth the density itself to preserve mass before taking logs. -/
theorem mollified_profile (hp : RegularDensity p g c B C)
    (hc : 0 < c) (hC : 0 ≤ C) (hv : LipschitzTest p a g C)
    (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1) (n) :
    Profile (Function.curry (mollifiedTest p n)) c C :=
  Envelope.profile (g := g) (fun j => ae_of_all _ (hp.grad_bound j)) hC hp hc hv hm n

theorem mollification (hp : RegularDensity p g c B C)
    (hc : 0 < c) (hC : 0 ≤ C) (hv : LipschitzTest p a g C)
    (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1) (t : ℝ) :
    Approximation (mollifiedTest p) (fun n => testGradient (mollifiedTest p n)) p g c B C t := by
  refine ⟨hc, hC, ?_, hp, fun z => ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := cellTimeVolume d) (φ := smallBump _) (smallBump_tendsto _) hp.continuous z,
    (hv.gradients t).tendsto⟩
  intro n
  have hu := mollified_profile hp hc hC hv hm n
  refine ⟨(hv.smooth n).smooth.continuous, ?_,
    fun j => ((hv.smooth n).derivative j).smooth.continuous.measurable, smoothSeq_bound hp.bounded n⟩
  intro u
  have he : testGradient (mollifiedTest p n) u =
      fun j => cellPartial j (Function.curry (mollifiedTest p n) u) := hu.gradient_eq u
  rw [he]
  have hs := hu.slice u
  exact ⟨hs.w11, hs.1.continuous, hu.lower u,
    fun j => (hs.partial j).1.continuous.measurable, hu.gradient u⟩

theorem average_approximation (hp : RegularDensity p g c B C)
    (hc : 0 < c) (hC : 0 ≤ C) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (ht : Tendsto h atTop (𝓝[>] 0)) (t : ℝ) :
    Approximation (fun n => timeAverage (h n) p) (fun n => averageGradient (h n) g)
      p g c B C t := by
  refine ⟨hc, hC, fun n => hp.average (hh n), hp,
    fun z => (timeAverage_tendsto hp.continuous z).comp ht, ?_⟩
  apply (cellSlab_ac d t).ae_le
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [timeAverage_ae (hp.measurable j) (hp.local_grad j)] with z hz
  exact hz.comp ht

end RoughReference

end JabinWang
