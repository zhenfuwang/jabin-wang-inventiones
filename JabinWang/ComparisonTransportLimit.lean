import JabinWang.ComparisonApproximation

/-!
# Closing the nonlinear transport term under first-order convergence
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

open SingularFlow

theorem prescribed_bound (hp : RegularDensity p g c B C)
    (hc : 0 < c) (hC : 0 ≤ C) (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (σ t : ℝ) :
    SourceBound F (prescribed κ e F f σ p g)
      (sourceConstant κ f B C / c + |σ| * (d * (C / c)) ^ 2) t := by
  have hq := hp.score hc t
  have hs := uniform_source_bound hp hC he hF hk hd
  refine ⟨((SingularFlow.measurable hp hF hk hd).div hp.continuous.measurable).add
    (measurable_const.mul ((gradient_measurable e hq.measurable).norm.measurable.pow_const 2)), ?_⟩
  filter_upwards [(cellSlab_ac d t).ae_le hs, Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := t)))] with z hz ht
  unfold prescribed logHeat
  refine (norm_add_le _ _).trans ?_
  rw [add_mul, norm_mul, Real.norm_eq_abs σ, testPower, norm_pow, norm_norm]
  refine add_le_add ((quotient_bound hc (hp.lower z) hz).trans_eq ?_) ?_
  · ring
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hq.norm he ht) 2)
      (abs_nonneg σ)).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
        (norm_nonneg _)))

namespace Approximation

variable (h : Approximation vₙ gₙ p g c B C t)
include h

theorem transport (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) :
    ∀ᵐ z ∂cellSlab d t, Tendsto (fun n => source κ F f e (vₙ n) (gₙ n) z)
      atTop (𝓝 (source κ F f e p g z)) := by
  filter_upwards [h.gradients, Measure.quasiMeasurePreserving_fst.ae (h.convolution hk),
    Measure.quasiMeasurePreserving_fst.ae (h.convolution hd)] with z hg hK hD
  refine Tendsto.neg (Tendsto.add (tendsto_finset_sum Finset.univ fun j _ => ?_)
    ((h.values z).mul (tendsto_const_nhds.add (hD () z.2))))
  exact (tendsto_const_nhds.add (hK j z.2)).mul (hg j)

theorem prescribed_limit (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (σ : ℝ) :
    ∀ᵐ z ∂cellSlab d t, Tendsto (fun n => prescribed κ e F f σ (vₙ n) (gₙ n) z)
      atTop (𝓝 (prescribed κ e F f σ p g z)) := by
  filter_upwards [h.transport hk hd e F f, h.scores.tendsto] with z hz hg
  have hv := gradient_tendsto (u := fun n => quotientGradient (vₙ n) (gₙ n))
    (g := quotientGradient p g) (z := z) e hg
  exact (hz.div (h.values z) (h.positive.trans_le (h.limit.lower z)).ne').add
    ((hv.norm.pow 2).const_mul σ)

theorem prescribed_integral (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hpath : Path q w e F f κ W U τ t) (σ : ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), Tendsto
      (fun n => integrated q (prescribed κ e F f σ (vₙ n) (gₙ n)) s)
      atTop (𝓝 (integrated q (prescribed κ e F f σ p g) s)) := by
  have hb (n) := prescribed_bound (h.seq n) h.positive h.nonneg hpath.basis hpath.field hk hd σ t
  exact (source_limit hb (h.prescribed_limit hk hd e F f σ) hpath.probability
    hpath.current).mono fun _ hs => hs.tendsto

end Approximation

end RoughReference

end JabinWang
