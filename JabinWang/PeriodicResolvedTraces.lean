import JabinWang.PeriodicResolvedPath

/-!
# Closed time traces and stability of resolved paths
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {C D : ℝ → Axis N d → ℝ} {μ : ℝ → Config N d → ℝ}
  {B ε : ℝ}

variable {A : (Config N d → ℝ) → Prop}

namespace ResolvedPath

variable (h : ResolvedPath A ρ C b σ T)
include h

theorem strong (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => eLpNorm (ρ s - ρ t) 1 (base N d)) (𝓝[Icc 0 T] t) (𝓝 0) := by
  have hv := ENNReal.tendsto_ofReal (h.strong_integral ht)
  rw [ENNReal.ofReal_zero] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm
    ((h.full.integrable hs).sub (h.full.integrable ht))]

theorem strong_trace (hv : ParticleVersion μ ρ T) (ht : t ∈ Icc 0 T) :
    StrongTraceAt μ ρ T t (ρ t) := by
  refine ⟨h.strong ht,((h.strong ht).mono_left (traceFilter_le T t)).congr' ?_⟩
  filter_upwards [hv.agree.filter_mono (show traceFilter T t ≤ ae (volume.restrict (Icc 0 T))
    from inf_le_right)] with s hs
  exact eLpNorm_congr_ae (hs.symm.sub (ae_eq_refl _))

theorem continuous (hf : BoundedObservable φ) :
    ContinuousOn (fun t => ∫ x, ρ t x * φ x ∂base N d) (Icc 0 T) := by
  intro t ht
  obtain ⟨L,hL⟩ := hf.bounded
  have hv := (h.strong_integral ht).mul_const L
  rw [zero_mul] at hv
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hi := h.full.integrable hs
  have hj := h.full.integrable ht
  rw [← integral_sub (hf.weighted hi) (hf.weighted hj),← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hi.sub hj).norm.mul_const L) (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hL x)) (norm_nonneg _)

theorem limit (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x) :
    JointLimit ρ ρ T :=
  ⟨hm,hp,h.full.mass,fun s hs _ hf hb =>
    (h.continuous ⟨hf,hb⟩ s hs).tendsto.mono_left (traceFilter_le _ _)⟩

variable (h' : ResolvedPath A μ D b σ T)
include h'

theorem contraction (h₀ : DeterminesEntropy A (halfSum (ρ 0) (μ 0))) (ht : t ∈ Icc 0 T) :
    (∫ x, ‖(ρ t - μ t) x‖ ∂base N d)^2 / 8 ≤ jensenShannon (ρ t) (μ t) ∧
    jensenShannon (ρ t) (μ t) ≤ jensenShannon (ρ 0) (μ 0) :=
  (h.budget t ht).observed_contraction (h'.budget t ht) ht.1 h.smooth h.diffusion h.tests
    (h.on_prefix ht) (h'.on_prefix ht) (h.inequality t ht) (h'.inequality t ht) h₀

theorem unique (h₀ : ρ 0 =ᵐ[base N d] μ 0) (ht : t ∈ Icc 0 T) :
    ρ t =ᵐ[base N d] μ t :=
  (h.budget t ht).observed_unique (h'.budget t ht) ht.1 h.smooth h.diffusion h.tests
    (h.on_prefix ht) (h'.on_prefix ht) (h.inequality t ht) (h'.inequality t ht) h.initial h₀

end ResolvedPath

end PeriodicFlow

end JabinWang
