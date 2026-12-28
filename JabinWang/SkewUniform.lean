import JabinWang.SkewConclusions
import JabinWang.SkewReferenceFull

/-!
# A common reference for all particle counts and all positive particle diffusivities
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ}
  {K θ ξ β : ℝ}

variable {l : ℝ × Cell d → ℝ}

open RoughReference FirstOrder
variable {M L ξ₀ C₀ R₀ : ℝ}

open SingularFlow

structure ClosedSolution (A : Potential d) (q : ℝ → Config N d → ℝ)
    (w : Fin N → SpaceTime N d → E) (e : Fin d → E) (F : Cell d → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (τ T : ℝ) : Prop
    extends Solution A q w e F f κ τ T where
  nonneg : ∀ s x, 0 ≤ q s x
  mass : ∀ s ∈ Icc 0 T, (∫ x, q s x ∂base N d) = 1
  inequality : ∀ s ∈ Icc 0 T, ExtendedDissipation q w f κ τ s
  finiteAt : absoluteKL (base N d) (q 0) ≠ ⊤ → ∀ s ∈ Icc 0 T, DissipationAt q w e f κ τ s

theorem zero_closed_iff :
    ClosedSolution 0 q w e F f κ τ T ↔ ClosedEntropySolution q w e F f κ τ T :=
  ⟨fun h => ⟨zero_solution_iff.mp h.toSolution,h.nonneg,h.mass,h.inequality,h.finiteAt⟩,
    fun h => ⟨zero_solution_iff.mpr h.toCompactEntropySolution,h.nonneg,h.mass,h.inequality,
      h.finiteAt⟩⟩

theorem Selected.toClosedSolution (h : Selected A ρ q w e F f κ τ T) (hτ : 0 < τ)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e) :
    ClosedSolution A q w e F f κ τ T :=
  ⟨h.prepared.solution,h.prepared.testing.nonneg,h.prepared.testing.mass,
    fun _ => h.dissipation hτ he hk hF,fun _ _ => h.finiteAt hτ he hk hF⟩

/-- The chosen reference is independent of N and the particle data.
For infinite initial entropy the estimate takes values in the extended reals. -/
structure Uniform (A : Potential d) (r v : ℝ → Cell d → ℝ) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (T σ c B C : ℝ) : Prop extends ReferenceVersion r v T c where
  selected : SelectedDensity r (Function.uncurry v) T c B (d*C)
  regularity : W1Reference v T c B (d*C)
  equation : ReferenceEquation A κ F v e σ T
  full : FullReference A κ F v e σ T
  estimate : ∀ {N : ℕ} {ρ : ℝ → Config N d → ℝ} {w : Fin N → SpaceTime N d → E} {τ : ℝ},
    0 < N → 0 < τ → Solution A ρ w e F f κ τ T →
    ∃ q, ParticleVersion ρ q T ∧ ClosedSolution A q w e F f κ τ T ∧
      QuadraticEstimate ρ q r v κ T σ τ c ∧
      (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ⊤ →
        Selected A ρ q w e F f κ τ T ∧ StrongTraceAt ρ q T 0 (ρ 0) ∧
        Conclusions ρ q w e r v κ f T σ τ c)

theorem uniform (hT : 0 < T) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : ReferenceEquation A κ F r e σ T) :
    ∃ v, Uniform A r v e F f κ T σ c B C := by
  obtain ⟨p,hp,he⟩ := heq.select hr hT e.orthonormal hF hk
  have hv := hp.reference hc
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  refine ⟨Function.curry p,hv,hp,selected_reference hp hC,he,
    he.full hp hC hT e.orthonormal hF hk,?_⟩
  intro N ρ w τ hN hτ hsol
  by_cases h0 : absoluteKL (base N d) (ρ 0) ≠ ⊤
  · obtain ⟨q,hq⟩ := hsol.selection hN hT hτ e hk hd hF h0
    have hu := hq.conclusions hN hT hτ e hk hd hF hc hr heq hv
    exact ⟨q,hq.version,hq.toClosedSolution hτ e.orthonormal (kernelSplit_chosen hk hd) hF,
      hu.quadratic,fun _ => ⟨hq,hq.strong_initial hN hT hτ e hk hd hF,hu⟩⟩
  obtain ⟨q,hq,hn,hm⟩ := hsol.toProbabilityData.version
  have hz := hq.initial_absolute.symm.trans (not_ne_iff.mp h0)
  have hinf := mt (hv.initial_kl hT.le hN hsol.toProbabilityData).1.mp h0
  exact ⟨q,hq,⟨hsol.congr hq,hn,fun s _ => hm s,fun _ _ => extendedDissipation_of_infinite hz,
      fun hi => (hi hz).elim⟩,
    quadraticEstimate_of_traces hN hT.le hv hsol.toProbabilityData (fun hi => (hinf hi).elim),
    fun hi => (hinf hi).elim⟩

end Skew

end

end JabinWang
