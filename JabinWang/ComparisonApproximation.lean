import JabinWang.ComparisonSource
import JabinWang.RelativeKernel

/-!
# Convergence of the densities, scores and singular convolutions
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

/-- Continuous approximants with a common first-order bound. The
gradients need only converge almost everywhere on the time slab.
There is no common bound on time derivatives or Hessians. -/
structure Approximation (v : ℕ → ℝ × Cell d → ℝ)
    (G : ℕ → ℝ → Fin d → Cell d → ℝ) (p : ℝ × Cell d → ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) (c B C t : ℝ) : Prop where
  positive : 0 < c
  nonneg : 0 ≤ C
  seq : ∀ n, RegularDensity (v n) (G n) c B C
  limit : RegularDensity p g c B C
  values : ∀ z, Tendsto (fun n => v n z) atTop (𝓝 (p z))
  gradients : ∀ᵐ z ∂cellSlab d t, ∀ j, Tendsto (fun n => G n z.1 j z.2) atTop (𝓝 (g z.1 j z.2))

namespace Approximation

variable (h : Approximation vₙ gₙ p g c B C t)
include h

theorem scores : GradientLimit (fun n => quotientGradient (vₙ n) (gₙ n))
    (quotientGradient p g) (C / c) t := by
  refine ⟨fun n => (h.seq n).score h.positive t, h.limit.score h.positive t, ?_⟩
  filter_upwards [h.gradients] with z hz j
  exact (hz j).div (h.values z) (h.positive.trans_le (h.limit.lower z)).ne'

theorem logs : ValueLimit (fun n a x => Real.log (vₙ n (a,x)))
    (fun a x => Real.log (p (a,x))) (max (-Real.log c) (Real.log B)) t :=
  ⟨fun n a => ((h.seq n).slices a).continuous.measurable.log,
    fun n a _ x => log_range h.positive ((h.seq n).lower (a,x))
      ((le_abs_self _).trans ((h.seq n).bounded (a,x))),
    fun a _ x => (h.values (a,x)).log (h.positive.trans_le (h.limit.lower _)).ne'⟩

theorem gradient_distance :
    ∀ᵐ a ∂volume.restrict (Icc 0 t), ∀ j,
      Tendsto (fun n => RelativeFlow.distance (gₙ n a j) (g a j)) atTop (𝓝 0) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h.gradients] with a ha j
  have hm (n) : AEStronglyMeasurable (fun x => |gₙ n a j x - g a j x|) (torusVolume d) :=
    (((h.seq n).slices a).measurable j |>.sub ((h.limit.slices a).measurable j)).abs.aestronglyMeasurable
  have hb (n) : ∀ᵐ x ∂torusVolume d, ‖|gₙ n a j x - g a j x|‖ ≤ C+C := by
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (add_le_add (((h.seq n).slices a).bound j x)
      ((h.limit.slices a).bound j x))
  have ht : ∀ᵐ x ∂torusVolume d, Tendsto (fun n => |gₙ n a j x - g a j x|) atTop
      (𝓝 (0 : ℝ)) := by
    filter_upwards [ha] with x hx
    simpa only [sub_self, abs_zero] using ((hx j).sub_const (g a j x)).abs
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ => C+C) hm (integrable_const _) hb ht

/-- At almost every time the convolution actually converges at every
spatial point, including for genuinely distributional kernels. -/
theorem convolution {ι : Type*} {A : CellAction d ι} (hk : NegSobolev A) :
    ∀ᵐ a ∂volume.restrict (Icc 0 t), ∀ i x,
      Tendsto (fun n => kernelConvolution A i (Function.curry (vₙ n) a) x) atTop
        (𝓝 (kernelConvolution A i (Function.curry p a) x)) := by
  filter_upwards [h.gradient_distance] with a ha i x
  have hl : Tendsto (fun n => negativeNorm A *
      ∑ j, RelativeFlow.distance (gₙ n a j) (g a j)) atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum Finset.univ (fun j _ => ha j)).const_mul (negativeNorm A)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => hk.convolution_gap i (((h.seq n).slices a).toTorusW11)
      ((h.limit.slices a).toTorusW11) x) hl

end Approximation

end RoughReference

end JabinWang
