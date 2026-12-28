import JabinWang.ComparisonEstimate
import JabinWang.ComparisonSize
import JabinWang.InviscidComparison
import JabinWang.SingularBalance

/-!
# From interior comparisons to the terminal cluster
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
  {t s ξ θ β K G B c M ξ η : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open SingularFlow

open FirstOrder

variable {T : ℝ}

theorem selected_prefix (hp : SelectedDensity r p T c B C)
    (ht : t ≤ T) : SelectedDensity r p t c B C :=
  ⟨hp.continuous, hp.periodic, hp.lower, hp.bounded, hp.mass, hp.spatial, hp.initial,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht) hp.agree⟩

/-- Data that remain available even if the external current is only
known to be integrable on strictly shorter time intervals. -/
structure Terminal (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (f : Cell d → ℝ) (κ : KernelDistribution d) (τ T : ℝ) : Prop where
  probability : ProbabilityData q T
  score : ∀ i, MemLp (densityScore q w i) 2 (particleLaw (jointVolume N d) q T)
  ceiling : ContinuousOn (entropyCeiling q w f κ τ) (Icc 0 T)
  defect : EntropyDefect (entropyDefect q w f κ τ) T

theorem terminal (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ τ T) :
    Terminal q w f κ τ T := by
  have hi := h.version.initial_absolute.symm.trans_ne h0
  have ht := (h.solution.interior hT hτ e hk hd hF.measurable hi).testing
  have hs := right_mem_Icc.mpr hT.le
  have hf := (h.solution.finiteAt hi T hs).fisher
  obtain ⟨_,hq⟩ := h.traces
  exact ⟨⟨hq.measurable, ⟨ae_of_all _ (hq.nonneg 0), hq.mass 0 (left_mem_Icc.mpr hT.le)⟩,
    (ae_restrict_mem measurableSet_Icc).mono fun a ha => ⟨ae_of_all _ (hq.nonneg a), hq.mass a ha⟩⟩,
    (ht.coordinates e.orthonormal hs hf).1,
    ht.continuousOn_ceiling hT.le e.orthonormal (kernelSplit_chosen hk hd) hF hf τ,
    (h.absolute_balance hN hT hτ e hk hd hF h0).defect⟩

/-- A bound on each shorter slab reaches every terminal cluster,
without requiring a global velocity current. -/
theorem Terminal.endpoint_of_local {Y : ℝ → ℝ} (hu : Terminal q w f κ τ T)
    (hT : 0 < T) (he : Orthonormal ℝ e) (hq : ClosedTraces ρ q (fun _ _ => 1) T Y)
    (hp : SelectedDensity r p T c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hl : let H := curve q (entropyCeiling q w f κ τ) (Function.curry p)
          ∀ t ∈ Ioo 0 T, ∀ s ∈ Icc 0 t, H s + retained q w e p (spatialGradient p) ξ θ s ≤
            shiftedUpper N (H 0) (quadraticGrowth κ θ c G) (η * (d * (G/c)) ^ 2) s) :
    let H := curve q (entropyCeiling q w f κ τ) (Function.curry p)
    ∀ s ∈ Icc 0 T, H s + retained q w e p (spatialGradient p) ξ θ s ≤
      shiftedUpper N (H 0) (quadraticGrowth κ θ c G) (η * (d * (G/c)) ^ 2) s := by
  intro H
  let D := retained q w e p (spatialGradient p) ξ θ
  let A := shiftedUpper N (H 0) (quadraticGrowth κ θ c G) (η * (d * (G/c)) ^ 2)
  have hv := hp.regular hC
  have hi (s) (hs : s ∈ Ico 0 T) : H s ≤ A s - D s := by
    obtain ⟨t,hst,ht⟩ := exists_between hs.2
    exact le_sub_iff_add_le.mpr (hl t ⟨hs.1.trans_lt hst,ht⟩ s ⟨hs.1,hst.le⟩)
  have hD : ContinuousOn D (Icc 0 T) := retained_continuous hv hc he hT.le
    hu.probability hq.nonneg hu.score ξ θ
  have hA : ContinuousOn A (Icc 0 T) := by unfold A shiftedUpper; fun_prop
  intro s hs
  apply le_sub_iff_add_le.mp
  rcases hs.2.eq_or_lt with hst | hst
  · subst s
    exact curve_terminal hq hT.le hu.ceiling (hp.reference hc).toTraceReference (hA.sub hD) hi
  exact hi s ⟨hs.1, hst⟩

theorem endpoint (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ τ T)
    (hp : SelectedDensity r p T c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hg : Envelope (spatialGradient p) G) (hG : 0 ≤ G)
    (heq : CompactFluxEquation κ F (Function.curry p) e σ T)
    (hθ : 0 < θ) (hξ : Damping σ τ ξ η) (hle : θ / 2 ≤ ξ) :
    let H := curve q (entropyCeiling q w f κ τ) (Function.curry p)
    ∀ s ∈ Icc 0 T, H s + retained q w e p (spatialGradient p) ξ θ s ≤
      shiftedUpper N (H 0) (quadraticGrowth κ θ c G) (η * (d * (G/c)) ^ 2) s := by
  have hu := terminal hN hT hτ e hk hd hF h0 h
  have hv := hp.regular hC
  obtain ⟨_, hb⟩ := control e hv hC hF hk hd
  have hw := heat_balance hv hC e.orthonormal hF hk hd hb.locally_integrable hT
    (selected_interior hp hC hT.le heq)
  obtain ⟨_, hq⟩ := h.traces
  refine hu.endpoint_of_local hT e.orthonormal hq hp hc hC ?_
  intro H t ht
  have hpath := Path.of_endpoint hN ht hτ e hk hd hF h0 h
  have href := ((selected_prefix hp ht.2.le).reference hc).toTraceReference
  exact hpath.estimate hk hd hv hc hC hp.mass href ht.2 hw hb hg hG hθ hξ hle

end RoughReference

end JabinWang
