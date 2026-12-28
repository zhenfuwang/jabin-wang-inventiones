import JabinWang.OriginalInteraction

/-!
# Time integrability of each interaction in Lemma 2
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder

variable {p : ℝ × Cell d → ℝ} {K : ℝ}

namespace RoughReference

noncomputable def divergenceRate (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (U : Fin d → Cell d → ℝ) (p : ℝ × Cell d → ℝ)
    (μ : Measure (State N d)) : ℝ :=
  -(∑ i, ∑ j, ∫ z, component (densityScore q w) e i j z * vectorRow U p i j z ∂μ) / N

theorem Terminal.divergence_rate (h : Terminal q w f κ τ T)
    (e : Fin d → E) (hn : ∀ s x, 0 ≤ q s x)
    (hk : KernelSplit κ W U K) (hp : SelectedDensity r p T c B C) (hc : 0 < c) (hC : 0 ≤ C) :
    HasRate q T (divergenceRate q w e U p) := by
  let μ := particleLaw (jointVolume N d) q T
  haveI : IsFiniteMeasure μ := h.probability.spacetime_finite (le_refl _)
  have hi (i j) : Integrable (component (densityScore q w) e i j) μ :=
    ((h.score i).integrable (by norm_num)).inner_const _
  have hr := hp.regular hC
  have ha : Approximation (fun _ => p) (fun _ => spatialGradient p)
      p (spatialGradient p) c B C T :=
    ⟨hc,hC,fun _ => hr,hr,fun _ => tendsto_const_nhds,
      ae_of_all _ fun _ _ => tendsto_const_nhds⟩
  unfold divergenceRate
  refine HasRate.div (HasRate.neg (HasRate.sum fun i => HasRate.sum fun j => ?_)) _
  exact HasRate.observable h.probability.measurable hn ((ha.vector hk μ i j).weight (hi i j)).limit

end RoughReference

theorem ParticleTestingData.divergenceRate_eq (h : ParticleTestingData q w e F T)
    (hv : ParticleVersion ρ q T) (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hp : SelectedDensity r p T c B C) (hc : 0 < c) (hC : 0 ≤ C) :
    interactionDivergence ρ κ r =ᵐ[volume.restrict (Icc 0 T)]
      fun s => divergenceRate q w e U p (particleSlice q s) := by
  have hu := scored_slices h.measurable h.nonneg h.mass
    (fisherGradient_of_joint h.measurable h.nonneg h.mass he h.fisher h.gradient) h.gradient
  filter_upwards [hu,hv.slice,hp.agree,ae_restrict_mem measurableSet_Icc]
    with s hs hq hr ht
  haveI := particleSlice_probability (h.nonneg s) (h.mass s ht)
  have ha := (hp.regular hC).slices s
  have hb : RelativeFlow.State (fun x => p (s,x)) (spatialGradient p s) c (max B C) :=
    ⟨⟨ha.toTorusW11,ha.continuous,ha.lower,ha.measurable,
      fun j x => (ha.bound j x).trans (le_max_right _ _)⟩,hc,
      fun x => (hp.bounded (s,x)).trans (le_max_left _ _),hp.mass s⟩
  rw [interactionDivergence,hq,← divergenceDifference_congr hr q s κ,hs.divergence_difference hk hb]
  refine congrArg (· / (N:ℝ)) (congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => integral_congr_ae ?_))
  filter_upwards [particleSlice_time q s] with z hz
  simp only [vectorRow,hz]
  rfl
end JabinWang
